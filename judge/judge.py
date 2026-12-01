#!/usr/bin/env python3
"""judge.py controls [--expect-fault]
judge.py challenge --goal DIR --problem ID --kind KIND --out DIR [--cut-parent ID --cut-children ID,ID,... --cut-theorem NAME]
judge.py answer --goal DIR --problem ID --kind KIND --answer FILE --out DIR [--answer-sha256 HEX] [--budget SECONDS]
                [--cut-parent ID --cut-children ID,ID,... --cut-theorem NAME]
judge.py verdict --plan FILE --fingerprint HEX --challenge FILE --answer-dir DIR [--jobs challenge=RESULT,answer=RESULT]
                 [--submission ID] [--answer-sha256 HEX] [--budget SECONDS]
judge.py corpus --goal DIR --corpus FILE

The Lean judge of Proving Ground, in three steps. The check workflow runs them as three jobs on
three machines.

    challenge   builds the goal's library and one challenge, with no answer present, and exports
                the challenge with Lean's own exporter. The export's SHA-256 is the problem's
                fingerprint: it changes when anything the statement means changes.
    answer      builds one answer inside a sandbox with no network, within a time budget, and
                exports it. This is the only step that runs submitted code, and nothing it reports
                in the answer's favour is believed. It hands on an export, or the reason there is
                none.
    verdict     runs Lean's own `lake comparator --paranoid` on the two exports and nothing else.
                It builds nothing and runs no submitted code.

A finding is one of three:

    accepted   in the verdict step: every control behaved, the judge exited with 0, and its output
               held exactly its own lines, ending with its closing line
    rejected   every control behaved, and the answer was not accepted
    fault      a control misbehaved, or something the answer never touched could not be fetched or
               built. A fault says nothing about the answer

Whether a finding is a fault is decided by the health of the machine: a pair that must be accepted
is judged before the answer is touched and again after it. The exit code alone is never believed,
since a sandbox that cannot start also exits with 1.

The judge's output is read on one rule: what is being judged can add text to it, and can take none
away. So a reading is believed only when each of the judge's own lines appears exactly once and in
the judge's order. Anything else is `unrecognised`, which is a rejection.

A cut is judged from its manifest in the goal, proving-ground/cuts/<id>.toml. A cut that was proposed from outside
the goal's repository is in no manifest: its parent, its children and its theorem's name are then given with the three --cut options, and the
problem's id must name no cut of the goal's own. Everything else is as for a cut of the goal's: the hypotheses
are the children's statements in the order given, the conclusion is the parent's, and the answer is Cuts/<id>.lean.

`corpus` runs all three steps on one machine: every answer already in the goal must be accepted, and
every file the corpus lists must draw the finding the corpus names.

Runs `lake` and `bwrap`, and writes files inside the goal directory and the output directory. It is
meant for a machine that is thrown away afterwards. PG_JUDGE_NO_SANDBOX=1 runs everything without a
sandbox. It exists so the corpus can be run on files one wrote oneself, on a machine where the
sandbox cannot start, and no workflow sets it."""
import argparse, hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile, time, tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
CONTROLS = os.path.join(os.path.dirname(HERE), "controls")
NO_SANDBOX = os.environ.get("PG_JUDGE_NO_SANDBOX") == "1"
OK_LINE = "Your solution is okay!"
STANDARD_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# The judge's checkers, in the order it runs them (Lake/CLI/Check.lean in the Lean 4.36.0 release).
KERNELS = ("Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default")
# The judge's refusals by comparison. Each is how the first line of its error output begins.
COMPARE = (("statement_mismatch", "Challenge and solution theorem statement do not match: '"),
           ("statement_mismatch", "Challenge and solution constant kind don't match: '"),
           ("statement_mismatch", "Solution constant is not a theorem: '"),
           ("definition_mismatch", "Const does not match between challenge and target '"),
           ("illegal_axiom", "Illegal axiom detected: '"),
           ("theorem_missing", "Const not found in solution: '"))
# What the judge always exports and compares, beside the theorem and the permitted axioms. A
# release that compares more makes every honest answer fail the corpus, which is the alarm.
PRIMITIVES = ("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight "
              "String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam").split()
QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
# The only reasons the answer step may give for a rejection. Each can only count against the answer.
ANSWER_REASONS = ("build_failed", "theorem_missing", "export_failed", "timeout", "resource_limit", "runs_code", "too_large", "not_utf8", "hidden_characters")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
ID = re.compile(r"[a-z][a-z0-9_]{0,62}")
GIVEN_CUT_CHILDREN = (2, 12)   # how many children a cut may have when it is given as inputs and is in no manifest
MAX_NAME = 200                 # characters of a theorem's name that is given as an input
HIDDEN = re.compile("[​-‏  ‪-‮⁠-⁤⁦-⁩﻿￹-￻\U000e0001-\U000e007f]")
# The lines the judge itself prints about a checker, as whole lines.
JUDGE_LINES = (("run", r"Running (.+) kernel on solution"), ("accepts", r"(.+) kernel accepts the solution"),
               ("rejected", r"(.+) kernel rejected the solution"), ("error", r"Error while interacting with (.+) kernel"))
# A checker that stopped at a limit of its own and reported no error in the proof. Each entry is the one line of
# the error output by which that checker says so, taken from a real run, and the limit's name for the message.
# A checker with no entry here is never read as having stopped at a limit.
LIMITS = {
    # colpg/proving-ground-mod3, low_4_0, 2026-11-30 (ledger entry 238): five checkers accepted, and lean4lean
    # ran out of its own steps on one declaration. The line's middle is a declaration's name, from the answer.
    "lean4lean": (re.compile(r"uncaught exception: at .+: \(kernel\) deterministic timeout"), "deterministic timeout"),
    # A run of the judge on the maintainer's machine, 2026-11-30, on a theorem that evaluates a long loop: both
    # Lean runs and nanoda accepted, lean4lean stopped as above, and these two ran out of the fuel they give one
    # declaration. Each says so in one line, after its notes. The name in it is a declaration's, from the answer.
    "con-leche": (re.compile(r"con-leche: internal error: fuel exhausted: defeq loop \[at theorem .+, fold position \d+\] \(--verified\) t=\d+(?:\.\d+)?s"), "fuel exhausted"),
    "con-ron": (re.compile(r"con-ron: error: fuel exhausted: defeq loop \[at thm .+, fold position \d+\] \(--verified\) t=\d+(?:\.\d+)?s"), "fuel exhausted"),
}
# Lines of the error output that are a checker's notes and carry no finding, as seen in those runs. A checker's
# notes come before anything else it says.
NOTES = {k: (re.compile(r"%s: \d+ inductive blocks modelled in-process: .*" % k),
             re.compile(r"%s: \d+ declarations hoisted ahead of the pinned Nat operations they ground: .*" % k)) for k in ("con-leche", "con-ron")}
MAX_ANSWER = 256 * 1024
MAX_MESSAGE = 2000            # characters of a rejection's message: room for Lean's first error, whole
# Where Lean's first error ends: at Lean's next message, or at the next line that is Lake's own.
AFTER_ERROR = re.compile(r"(?:error|warning|info|trace):|[✖✔⚠ℹ] \[\d+/\d+\] |Some required targets logged failures:")
MAX_EXPORT = 1 << 30          # bytes of an answer's export
DISK_MARGIN = 2 << 30         # the build is stopped when less than this is free
CONTROL_SECONDS = 180
CGROUP = os.environ.get("PG_CGROUP", "")  # a control group that setup.sh made, with limits on memory and processes
# What an answer may not hold, because it runs code while the file builds or lets the file write
# commands of its own. Each was shown to run code: corpus/runs_code/ has one file for each way in.
# The rule is lexical and reads the raw text, comments and strings included. A wrong refusal costs
# a reworded comment; a lexer of ours that disagreed with Lean's would cost more.
W = lambda *words: r"(?<![\w'])(?:%s)(?![\w'])" % "|".join(words)
RUNS_CODE = (
    ("a command that runs code", r"#eval|" + W("run_cmd", "run_elab", "run_meta", "initialize", "builtin_initialize")),
    ("a command that defines syntax or what it does", W("elab", "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat", r"(?:builtin_)?d?simproc(?:_decl)?")),
    ("a tactic or term that runs code", W("run_tac", "by_elab")),
    ("a name that reaches the system or the elaborator", W("IO", "EIO", "BaseIO", "unsafeIO", "unsafeBaseIO", "unsafe", "MetaM", "TacticM", "TermElabM", "CommandElabM", "CoreM", "MacroM", "SimpM", "DelabM",
                                                           "CommandElab", "TermElab", "Lake", "runFrontend", "loadDynlib")),
)
# An attribute can install code, and a library can add such attributes faster than a list of bad
# ones could follow. So an answer may use only the attributes named here, and every other is refused.
ALLOWED_ATTRIBUTES = frozenset(("simp simps reducible irreducible semireducible instance ext norm_cast push_cast coe refl symm trans congr gcongr mono "
                                "fun_prop continuity measurability inline noinline specialize nolint inherit_doc elab_as_elim induction_eliminator "
                                "cases_eliminator match_pattern class to_additive").split())
ATTRIBUTE_OPEN = re.compile(r"@\[|" + W("attribute") + r"\s*\[")
# What may stand between an attribute list's brackets. Lean allows a comment, a string or another
# bracket there, and a `]` inside one of those would end the list early for a rule that looked for
# the first `]`. So none of them may appear: the list must be readable to its end as plain words.
ATTRIBUTE_BODY = re.compile(r"[\w.'\s,←↓]*")
GOAL_ERRORS = (AssertionError, KeyError, OSError, tomllib.TOMLDecodeError)
sha = lambda b: hashlib.sha256(b).hexdigest()


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""): h.update(block)
    return h.hexdigest()


def run(cmd, cwd, timeout, env=None, stdout_to=None, watch=None):
    """One command in a process group of its own, the whole group killed at the time limit, or when
    `watch`, asked once a second, gives a reason to stop.
    Returns (exit code; stdout; stderr; seconds). The exit code is None at the time limit, and the
    watcher's reason, a string, if the watcher stopped it."""
    t0 = time.time(); sink = open(stdout_to, "wb") if stdout_to else subprocess.PIPE; rc = out = err = None
    try:
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=sink, stderr=subprocess.PIPE, start_new_session=True)
        while True:
            try:
                out, err = p.communicate(timeout=1); rc = p.returncode; break
            except subprocess.TimeoutExpired:
                why = watch() if watch else None
                if why is None and time.time() - t0 < timeout: continue
                try: os.killpg(p.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError): pass
                out, err = p.communicate(); rc = why; break
    finally:
        if stdout_to: sink.close()
    text = lambda b: (b or b"").decode("utf-8", "replace")
    return rc, text(out), text(err), round(time.time() - t0, 1)


def in_sandbox(cmd, goal, timeout, stdout_to=None, watch=None):
    """A command on the goal with no network, a read-only system, an empty home and a process space
    of its own. It can write only the goal's .lake directory. The arguments are the ones Lean's own
    judge gives bwrap (Lake/CLI/Check.lean in the 4.36.0 release).

    The writable .lake holds .lake/packages too, so an answer can rewrite a dependency's compiled
    files for its own build. That is harmless only while two things stay true. The verdict step
    replays everything in the export against a challenge export the answer never touched. And once
    an answer has been built, nothing outside the sandbox runs `lake` in that goal directory:
    whatever did would run what the answer left there.

    Where setup.sh made a control group, the command runs inside it, so that an answer cannot take
    all of the machine's memory or fill its process table."""
    env = {"PATH": os.environ["PATH"], "LEAN_ABORT_ON_PANIC": "1"}
    dot = os.path.join(goal, ".lake"); os.makedirs(dot, exist_ok=True)
    if NO_SANDBOX: return run(cmd, goal, timeout, env=dict(os.environ, **env), stdout_to=stdout_to, watch=watch)
    lean = os.path.dirname(os.path.dirname(os.path.realpath(shutil.which("lake"))))
    a = ["bwrap", "--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root", "--tmpfs", "/run/user", "--tmpfs", "/tmp", "--dir", "/tmp/home",
         "--dev", "/dev", "--proc", "/proc", "--clearenv", "--tmpfs", "/run", "--tmpfs", "/var",
         "--ro-bind", goal, goal, "--ro-bind", lean, lean, "--bind", dot, dot]
    for k, v in env.items(): a += ["--setenv", k, v]
    a += ["--setenv", "HOME", "/tmp/home", "--unshare-all", "--die-with-parent", "--new-session", "--chdir", goal, "--"]
    if CGROUP:
        # The shell puts itself in the group and then becomes bwrap, so every process of the build is in it.
        a = ["bash", "-c", 'echo $$ | sudo -n tee "$0/cgroup.procs" > /dev/null && exec "$@"', CGROUP] + a
    return run(a + cmd, goal, timeout, stdout_to=stdout_to, watch=watch)


def oom_kills():
    """How many times the control group's memory limit has killed a process, or None without a group."""
    try: return int(re.search(r"^oom_kill (\d+)$", open(os.path.join(CGROUP, "memory.events")).read(), re.M).group(1))
    except (OSError, AttributeError): return None


def process_refusals():
    """How many times the control group's limit on processes has refused a new process or thread, or None without
    a group. The kernel counts them on the line `max` of the group's pids.events."""
    try: return int(re.search(r"^max (\d+)$", open(os.path.join(CGROUP, "pids.events")).read(), re.M).group(1))
    except (OSError, AttributeError): return None


def memory_peak():
    """The most memory the control group has held at one time since setup.sh made it, in bytes. None without a
    group, or where the kernel does not keep the figure. A job makes its group once and runs the answer's build, or
    the judging of the two exports, inside it: the controls run outside it. So this is the peak of that work."""
    if not CGROUP: return None
    try: return int(open(os.path.join(CGROUP, "memory.peak")).read().strip())
    except (OSError, ValueError): return None


def kernel_clock(path, now=time.time):
    """Returns (first, look). `look` reads what the judge has written to `path` since it last looked and notes in
    `first` when each of the judge's own lines first appeared, in seconds from now. run() calls it once a second,
    so the times are good to about a second. It never gives a reason to stop. look(True) also reads a last line
    that has no line break."""
    first = {}; t0 = now(); state = {"at": 0, "rest": b""}
    def look(last=False):
        try:
            with open(path, "rb") as f: f.seek(state["at"]); new = f.read()
        except OSError: return None
        state["at"] += len(new); lines = (state["rest"] + new).split(b"\n"); state["rest"] = b"" if last else lines.pop()
        seen = round(now() - t0, 1)
        for raw in lines:
            line = raw.decode("utf-8", "replace").rstrip("\r")
            for word, pattern in JUDGE_LINES:
                m = re.fullmatch(pattern, line)
                if m: first.setdefault((word, m.group(1)), seen); break
        return None
    return first, look


def kernel_times(first, total):
    """[{name, outcome, seconds}] for the checkers in their order, from what kernel_clock noted: from the line that
    says a checker starts to the line that says what it found. It is a measurement and no part of the finding: the
    finding is read from the whole output, strictly, by read_strict. Where a line was not seen the figure is None,
    and all the figures are None when the output of a run of some seconds arrived in one piece, which times nothing."""
    at = sorted(set(first.values()))
    flat = total is not None and total > 3 and (not at or at[-1] - at[0] < 1.5)
    rows = []
    for k in KERNELS:
        start = first.get(("run", k)); ends = [first[x] for x in (("accepts", k), ("rejected", k), ("error", k)) if x in first]
        outcome = "accepted" if ("accepts", k) in first else "rejected" if ("rejected", k) in first else None
        rows.append({"name": k, "outcome": outcome, "seconds": None if flat or start is None or not ends else round(max(0.0, min(ends) - start), 1)})
    return rows


def comparator(cwd, challenge, solution, theorem, axioms, timeout, exports=None, stdout_to=None, watch=None):
    """One run of Lean's judge. With `exports` it judges two export files and builds nothing. With `stdout_to`
    the judge's standard output goes to that file and is not returned."""
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
        json.dump({"challenge_module": challenge, "solution_module": solution, "theorem_names": [theorem], "permitted_axioms": axioms}, f); cfg = f.name
    cmd = ["lake", "comparator", "--paranoid", "--config", cfg]
    if exports: cmd += ["--challenge-from-export", exports[0], "--solution-from-export", exports[1]]
    if NO_SANDBOX: cmd.append("--inadvisably-no-sandbox")
    if exports and CGROUP: cmd = ["bash", "-c", 'echo $$ | sudo -n tee "$0/cgroup.procs" > /dev/null && exec "$@"', CGROUP] + cmd
    try: return run(cmd, cwd, timeout, stdout_to=stdout_to, watch=watch)
    finally: os.unlink(cfg)


def stopped_at_limit(refused, errs):
    """Did every checker that refused stop at a limit of its own? `errs` are the lines of the error output.
    Returns [(checker, limit)], or None. It is None unless the WHOLE error output is accounted for, in the order
    the checkers ran: for each checker its notes, if it has any, and then, if it refused, its one limit line;
    and after the last checker only the judge's own line that a refusing checker exited. A name from the answer
    can reach the error output inside a checker's message, and can hold a line break. So one more line of any
    kind, a second limit line, a limit line of a checker that did not refuse, or a line out of its place, and
    the reading is not this one: an error in the proof is never hidden by it."""
    if not refused or any(k not in LIMITS for k in refused): return None
    i = 0
    for k in KERNELS:
        while i < len(errs) and any(n.fullmatch(errs[i]) for n in NOTES.get(k, ())): i += 1
        if k in refused:
            if i >= len(errs) or not LIMITS[k][0].fullmatch(errs[i]): return None
            i += 1
    for line in errs[i:]:
        m = re.fullmatch(r"error: (.+) exited with \d+", line)
        if not (m and m.group(1) in refused): return None
    return [(k, LIMITS[k][1]) for k in refused]


def read_strict(rc, out, err, theorem):
    """Reads one run of the judge on two exports. Returns (outcome, reason code, message).
    Names in an export can reach the output through a checker's own messages, so every line of the
    judge's own must be there exactly once and in its order, or the reading is `unrecognised`."""
    if rc is None: return "rejected", "timeout", "the judge's checkers did not finish inside the time budget"
    said = []
    for line in out.split("\n"):
        line = line.rstrip("\r")
        for word, pattern in JUDGE_LINES:
            m = re.fullmatch(pattern, line)
            if m: said.append((word, m.group(1))); break
        else:
            if line == OK_LINE: said.append(("ok", ""))
    errs = [l for l in err.split("\n") if l.strip() and not l.startswith("WARNING: Sandbox disabled")]
    lost = ("rejected", "unrecognised", "the judge's output is not one of its own findings (exit code %s)" % rc)
    if not said:
        # Nothing ran but the comparison. Its refusal is the first line of the error output.
        if rc == 1 and errs:
            for code, start in COMPARE:
                if errs[0].startswith("error: " + start):
                    if code == "theorem_missing" and errs[0] != "error: %s%s'" % (start, theorem): return lost
                    return "rejected", code, errs[0][:300]
        return lost
    closed = said[-1] == ("ok", ""); body = said[:-1] if closed else said
    if len(body) != 2 * len(KERNELS): return lost
    for i, k in enumerate(KERNELS):
        if body[2 * i] != ("run", k) or body[2 * i + 1] not in (("accepts", k), ("rejected", k)): return lost
    refused = [k for word, k in body if word == "rejected"]; passed = [k for word, k in body if word == "accepts"]
    if not refused: return ("accepted", "accepted", OK_LINE) if rc == 0 and closed else lost
    if closed or rc != 1: return lost
    if passed:
        # Some accept and some refuse. If every one that refused only stopped at a limit of its own, no checker
        # found an error: the answer is still rejected, because it has to pass them all, but the checkers did
        # not disagree about the proof. `checkers_disagree` is kept for a refusal that names a real error.
        limit = stopped_at_limit(refused, [l.rstrip("\r") for l in errs])
        if limit:
            return "rejected", "checker_limit", ("%s %sstopped at a limit of its own and reported no error in the proof; accepted by %s"
                                                 % (", ".join("%s (%s)" % kl for kl in limit), "each " if len(limit) > 1 else "", ", ".join(passed)))[:300]
        return "rejected", "checkers_disagree", ("rejected by %s; accepted by %s" % (", ".join(refused), ", ".join(passed)))[:300]
    return "rejected", "checker_rejected", "rejected by every checker: %s" % ", ".join(refused)


def control(solution):
    """The judge on a pair of the checker's own files. Returns [outcome, reason code, message]."""
    rc, out, err, _ = comparator(CONTROLS, "Challenge", solution, "Control.two_plus_two", STANDARD_AXIOMS, CONTROL_SECONDS)
    if rc == 0 and OK_LINE in out: return ["accepted", "accepted", OK_LINE]
    lines = [l.strip() for l in (out + err).split("\n") if l.strip()]
    if rc == 1 and any(l.startswith("error: Illegal axiom detected: 'sorryAx'") for l in lines): return ["rejected", "illegal_axiom", "error: Illegal axiom detected: 'sorryAx'"]
    tell = next((l for l in lines if "bwrap" in l), None) or next((l for l in reversed(lines) if l.startswith("error:")), lines[-1] if lines else "no output")
    return ["fault", "fault", tell[:300]]


def controls(after=False):
    """Before an answer: a pair that must be accepted and a pair that must be refused. After it: the
    first pair again. Returns (ok, detail)."""
    good = control("Good")
    if after: return good[0] == "accepted", {"good": good}
    bad = control("Bad")
    return good[0] == "accepted" and bad[:2] == ["rejected", "illegal_axiom"], {"good": good, "bad": bad}


def manifest(goal, sub, ident):
    assert ID.fullmatch(ident), "not an identifier: %r" % ident
    m = tomllib.load(open(os.path.join(goal, "proving-ground", sub, ident + ".toml"), "rb"))
    assert m.get("id") == ident, "the manifest's id is not its file name"
    return m


def lean_name(x):
    assert isinstance(x, str) and NAME.fullmatch(x), "not a Lean name: %r" % (x,)
    return x


def given_cut(parent, children, theorem):
    """The cut that a check's inputs describe, or None when they describe none. `children` is the ids with commas
    between them, or a list of them. Raises AssertionError for what cannot be a cut. It reads no goal: whether the
    ids name problems of a goal is for plan() to say."""
    if isinstance(children, str): children = [c for c in children.split(",")] if children else []
    if not parent and not children and not theorem: return None
    assert isinstance(parent, str) and ID.fullmatch(parent), "the cut's parent is not an identifier: %r" % (parent,)
    assert isinstance(children, list) and all(isinstance(c, str) and ID.fullmatch(c) for c in children), "a child of the cut is not an identifier: %r" % (children,)
    lo, hi = GIVEN_CUT_CHILDREN
    assert lo <= len(children) <= hi, "a cut that is given has %d to %d children, and this one has %d" % (lo, hi, len(children))
    assert len(set(children)) == len(children), "a child of the cut is named twice"
    assert parent not in children, "the cut's parent is one of its own children"
    assert isinstance(theorem, str) and len(theorem) <= MAX_NAME, "the cut's theorem is not a name"
    return {"parent": parent, "children": children, "theorem": lean_name(theorem)}


def plan(goal, problem, kind, cut=None):
    """What to judge, written from the names in the goal's manifests and nothing else. `cut` is a cut that is in no
    manifest, as given_cut() returns it: then the cut's parent, children and theorem are taken from it, and the
    statements still from the manifests of the problems it names."""
    g = tomllib.load(open(os.path.join(goal, "proving-ground", "goal.toml"), "rb"))
    stm, axioms = lean_name(g["statements"]), [lean_name(a) for a in g["permitted_axioms"]]
    mk = lambda cm, text, sm, rel, th: {"problem": problem, "answer_kind": kind, "challenge_module": cm, "challenge_text": text, "solution_module": sm, "answer_path": rel, "theorem": th, "axioms": axioms}
    assert cut is None or kind == "cut", "a cut's parent, children and theorem are given only with a cut"
    if kind in ("proof", "refutation"):
        p = manifest(goal, "problems", problem); th, st = lean_name(p["theorem"]), lean_name(p["statement"])
        if kind == "refutation":
            assert p["kind"] == "settle", "only a settle problem can be refuted"
            return mk("Problems.%s_neg" % problem, "import %s\n\ntheorem %s_neg : ¬ %s := sorry\n" % (stm, th, st), "Proofs.%s_neg" % problem, "Proofs/%s_neg.lean" % problem, th + "_neg")
        return mk("Problems." + problem, "import %s\n\ntheorem %s : %s := sorry\n" % (stm, th, st), "Proofs." + problem, "Proofs/%s.lean" % problem, th)
    assert kind == "cut", "unknown kind of answer: %r" % kind
    if cut is None: c = manifest(goal, "cuts", problem)
    else:
        # Read again here, so that nothing reaches a challenge's text that given_cut() would have refused.
        c = given_cut(cut.get("parent"), cut.get("children"), cut.get("theorem"))
        assert c is not None and ID.fullmatch(problem), "not an identifier: %r" % problem
        assert not os.path.lexists(os.path.join(goal, "proving-ground", "cuts", problem + ".toml")), "the goal has a cut of its own under the id %s" % problem
    parent = manifest(goal, "problems", c["parent"])
    hyps = " ".join("(h%d : %s)" % (i + 1, lean_name(manifest(goal, "problems", k)["statement"])) for i, k in enumerate(c["children"]))
    made = mk("Problems.cut_" + problem, "import %s\n\ntheorem %s %s : %s := sorry\n" % (stm, lean_name(c["theorem"]), hyps, lean_name(parent["statement"])), "Cuts." + problem, "Cuts/%s.lean" % problem, lean_name(c["theorem"]))
    # A cut that was given is in no manifest, so the plan itself says which cut this is.
    return made if cut is None else dict(made, cut=c)


def export(goal, module, p, path, timeout=900, watch=None):
    """Lean's own exporter on one module: the theorem, the axioms, and all they reach."""
    decls = (QUOT if "Quot.sound" in p["axioms"] else []) + [p["theorem"]] + p["axioms"] + PRIMITIVES
    return in_sandbox(["lake", "env", "leanexport", module, "--"] + decls, goal, timeout, stdout_to=path, watch=watch)


def first_error(text, default):
    return next((l.strip() for l in text.split("\n") if l.strip().startswith("error:") and "build failed" not in l), default)[:300]


def bounded(text, limit=MAX_MESSAGE):
    """`text`, or its beginning with a last line that says how long the whole was. The cut falls at
    the end of a line where there is one, so that no line is left half said."""
    if len(text) <= limit: return text
    note = "\n[cut: this message is %d characters long]" % len(text)
    head = text[:limit - len(note)]; at = head.rfind("\n")
    return (head[:at] if at > 0 else head) + note


def whole_error(text, default):
    """Lean's first error with the lines that belong to it: the goal it could not close, the two
    sides that do not match. It ends where Lean's next message or Lake's next line begins. This is
    the message a prover gets, so it is not cut to one line as `first_error` is. What an answer
    makes Lean print can only lengthen it, and `bounded` holds it to MAX_MESSAGE characters."""
    lines = text.split("\n")
    start = next((i for i, l in enumerate(lines) if l.strip().startswith("error:") and "build failed" not in l), None)
    if start is None: return default
    end = next((j for j in range(start + 1, len(lines)) if AFTER_ERROR.match(lines[j])), len(lines))
    return bounded("\n".join(lines[start:end]).strip())


def make_challenge(goal, problem, kind, out, seconds=1500, cut=None):
    """The challenge step. Returns the plan with the fingerprint; the export is <out>/challenge.ndjson.
    Any failure here is the goal's, and raises. A goal check, which makes every challenge of a goal
    in one job, gives `seconds` to keep the whole of it inside its time limit."""
    p = plan(goal, problem, kind, cut); t0 = time.time(); os.makedirs(out, exist_ok=True)
    path = os.path.join(goal, p["challenge_module"].replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(path), exist_ok=True); open(path, "w", encoding="utf-8").write(p["challenge_text"])
    rc, o, e, _ = in_sandbox(["lake", "build", p["challenge_module"]], goal, seconds)
    assert rc == 0, "the challenge does not build (exit %s): %s" % (rc, first_error(o + e, (o + e).strip()[-300:]))
    exp = os.path.join(out, "challenge.ndjson"); rc, _, e, _ = export(goal, p["challenge_module"], p, exp, timeout=min(900, seconds))
    assert rc == 0, "the challenge could not be exported (exit %s): %s" % (rc, e.strip()[-300:])
    return dict(p, fingerprint=sha_file(exp), export_bytes=os.path.getsize(exp), seconds=round(time.time() - t0, 1))


def runs_code(text):
    """The first thing in a file that would run code while it builds, as (what it is, the text, its line), or None."""
    found = []
    for what, pattern in RUNS_CODE:
        m = re.search(pattern, text)
        if m: found.append((m.start(), what, m.group(0)))
    for a in ATTRIBUTE_OPEN.finditer(text):
        end = ATTRIBUTE_BODY.match(text, a.end()).end()
        if end >= len(text) or text[end] != "]":
            found.append((a.start(), "an attribute list that cannot be read to its end as plain words", text[a.start():end + 1].split("\n")[0][:40])); continue
        for entry in text[a.end():end].split(","):
            words = entry.split()
            while words and words[0] in ("local", "scoped"): words = words[1:]
            if not words or words[0] not in ALLOWED_ATTRIBUTES:
                found.append((a.start(), "an attribute that is not among those an answer may use", words[0] if words else "@[")); break
    if not found: return None
    at, what, piece = min(found)
    return what, piece, text.count("\n", 0, at) + 1


def declares(text, theorem):
    """Whether a file declares the theorem by its name, at the start of a line.
    The space before the keyword is kept to the declaration's own line. `\\s*` there would run on
    across line breaks, and on a file of blank lines every line start would be tried against the
    rest of the file: time quadratic in the file's length, spent before the sandbox is reached.
    The matches are the same, since one that began on an earlier line also begins on this one."""
    return re.search(r"^[^\S\n]*(?:theorem|lemma)\s+%s(?![A-Za-z0-9_'.])" % re.escape(theorem), text, re.M) is not None


def screen(raw, theorem, code=True):
    """The form screen. Returns a reason for refusal, or None. Soundness never rests on it: the
    judge must hold with `code` off, and the corpus runs the files that attack the judge that way."""
    if len(raw) > MAX_ANSWER: return "too_large", "the file is larger than %d bytes" % MAX_ANSWER
    try: text = raw.decode("utf-8")
    except UnicodeDecodeError: return "not_utf8", "the file is not valid UTF-8"
    if HIDDEN.search(text): return "hidden_characters", "the file holds direction-changing or zero-width characters"
    if not declares(text, theorem): return "theorem_missing", "the file does not declare %s" % theorem
    hit = runs_code(text) if code else None
    if hit: return "runs_code", "line %d holds `%s`, %s. An answer may run no code while it builds" % (hit[2], hit[1], hit[0])
    return None


def build_answer(goal, problem, kind, raw, budget, out, restore=False, screen_code=True, disk_margin=DISK_MARGIN, cut=None):
    """The answer step. Returns a report whose state is `exported` (the export is
    <out>/solution.ndjson) or `rejected`, with a reason from ANSWER_REASONS. One time budget covers
    the build and the export together, and both are stopped if the disk runs short."""
    p = plan(goal, problem, kind, cut); os.makedirs(out, exist_ok=True); t0 = time.time()
    rep = {"problem": problem, "answer_kind": kind, "theorem": p["theorem"], "answer_sha256": sha(raw)}
    no = lambda code, message, tail="": dict(rep, state="rejected", reason_code=code, message=bounded(message), seconds=round(time.time() - t0, 1), log_tail=tail[-4000:])
    bad = screen(raw, p["theorem"], code=screen_code)
    if bad: return no(*bad)
    path = os.path.join(goal, p["answer_path"]); kept = open(path, "rb").read() if restore and os.path.exists(path) else None
    os.makedirs(os.path.dirname(path), exist_ok=True); open(path, "wb").write(raw)
    exp = os.path.join(out, "solution.ndjson"); killed = oom_kills(); turned_away = process_refusals()
    disk = lambda: "the disk" if shutil.disk_usage(goal).free < disk_margin else None
    size = lambda: disk() or ("the size of the export" if os.path.exists(exp) and os.path.getsize(exp) > MAX_EXPORT else None)
    over = lambda why, tail: no("resource_limit", "the answer used more of %s than a check allows" % why, tail)
    # A build that the limit on processes stopped ends with whatever Lean says when it cannot start a thread: an
    # exit code, an abort, or nothing. Read as a file that does not build, that tells a prover to mend a sound file.
    # So a step that failed while the group refused a process is read as the limit. One that succeeded is not.
    crowded = lambda: turned_away is not None and process_refusals() != turned_away
    full = lambda tail: no("resource_limit", "the answer ran more processes and threads at one time than a check allows", tail)
    late = lambda tail: no("timeout", "the answer was not built and exported inside the time budget of %d seconds" % budget, tail)
    try:
        rc, o, e, _ = in_sandbox(["lake", "build", p["solution_module"]], goal, budget, watch=disk); text = o + e
        if rc is None: return late(text)
        if isinstance(rc, str): return over(rc, text)
        if killed is not None and oom_kills() != killed: return over("the memory", text)
        if rc != 0 and crowded(): return full(text)
        if rc != 0: return no("build_failed", whole_error(text, "the answer does not build"), text)
        rc, _, e2, _ = export(goal, p["solution_module"], p, exp, timeout=max(1, budget - (time.time() - t0)), watch=size)
        if rc != 0:
            if os.path.exists(exp): os.unlink(exp)
            if rc is None: return late(e2)
            if isinstance(rc, str): return over(rc, e2)
            if killed is not None and oom_kills() != killed: return over("the memory", e2)
            if crowded(): return full(e2)
            if ("Constant %s not found" % p["theorem"]) in e2: return no("theorem_missing", "the answer does not declare %s" % p["theorem"], e2)
            return no("export_failed", "the answer built, and what it built could not be exported", e2)
        return dict(rep, state="exported", export_bytes=os.path.getsize(exp), seconds=round(time.time() - t0, 1), log_tail=text[-4000:])
    finally:
        if restore:
            if kept is None: os.unlink(path)
            else: open(path, "wb").write(kept)


def judge_exports(p, challenge, solution, budget):
    """The verdict step's judgement: Lean's judge on two exports, in an empty directory.
    Returns (outcome, reason code, message, seconds, log tail, what each checker took)."""
    empty = tempfile.mkdtemp(prefix="pg-verdict-"); killed = oom_kills()
    # The judge's output goes to a file outside the directory it works in, so that it can be read while the judge runs.
    fd, log = tempfile.mkstemp(prefix="pg-judge-out-"); os.close(fd); first, look = kernel_clock(log)
    try:
        rc, _, e, secs = comparator(empty, p["challenge_module"], p["solution_module"], p["theorem"], p["axioms"], budget,
                                    exports=(os.path.abspath(challenge), os.path.abspath(solution)), stdout_to=log, watch=look)
        look(True); o = open(log, "rb").read().decode("utf-8", "replace")
    finally:
        shutil.rmtree(empty, ignore_errors=True); os.unlink(log)
    kernels = kernel_times(first, secs)
    if killed is not None and oom_kills() != killed: return ("rejected", "resource_limit", "checking the answer used more of the memory than a check allows", secs, (o + e)[-4000:], kernels)
    return read_strict(rc, o, e, p["theorem"]) + (secs, (o + e)[-4000:], kernels)


def lean_version():
    try: return subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()
    except OSError: return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("controls", allow_abbrev=False); c.add_argument("--expect-fault", action="store_true")
    h = sub.add_parser("challenge", allow_abbrev=False)
    for n in ("--goal", "--problem", "--kind", "--out"): h.add_argument(n, required=True)
    a = sub.add_parser("answer", allow_abbrev=False)
    for n in ("--goal", "--problem", "--kind", "--answer", "--out"): a.add_argument(n, required=True)
    for x in (h, a):
        for n in ("--cut-parent", "--cut-children", "--cut-theorem"): x.add_argument(n, default="")
    a.add_argument("--answer-sha256", default=""); a.add_argument("--budget", type=int, default=900)
    v = sub.add_parser("verdict", allow_abbrev=False)
    for n in ("--plan", "--fingerprint", "--challenge", "--answer-dir"): v.add_argument(n, required=True)
    v.add_argument("--jobs", default=""); v.add_argument("--submission", default=""); v.add_argument("--answer-sha256", default=""); v.add_argument("--budget", type=int, default=900)
    k = sub.add_parser("corpus", allow_abbrev=False); k.add_argument("--goal", required=True); k.add_argument("--corpus", required=True)
    A = ap.parse_args()

    if A.cmd == "controls":
        ok, detail = controls(); print(json.dumps(detail, indent=1))
        if A.expect_fault:
            if detail["good"][0] == "accepted": print("the sandbox starts on this machine as it comes: nothing to test here"); sys.exit(0)
            sys.exit(0 if detail["good"][0] == "fault" and detail["bad"][0] == "fault" else "a judge that cannot start must read as a fault, and it read as %s / %s" % (detail["good"][0], detail["bad"][0]))
        sys.exit(0 if ok else "the controls misbehaved: the judge is not working on this machine")

    if A.cmd == "challenge":
        # Trusted with the fingerprint: it is given the goal and never the answer.
        p = make_challenge(os.path.abspath(A.goal), A.problem, A.kind, A.out, cut=given_cut(A.cut_parent, A.cut_children, A.cut_theorem))
        small = {x: p[x] for x in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "fingerprint", "cut") if x in p}
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                f.write("fingerprint=%s\nplan=%s\ntoolchain=%s\n" % (p["fingerprint"], json.dumps(small), open(os.path.join(A.goal, "lean-toolchain"), encoding="utf-8").read().strip()))
        print(json.dumps(dict(small, export_bytes=p["export_bytes"], seconds=p["seconds"]), indent=1)); return

    if A.cmd == "answer":
        # Not trusted: it runs the answer. Its report is believed only where it counts against the answer.
        raw = open(A.answer, "rb").read(); os.makedirs(A.out, exist_ok=True)
        rep = {"kind": "proving-ground.answer-report.v1", "answer_sha256": sha(raw), "sandbox_route": os.environ.get("PG_SANDBOX_ROUTE")}
        fault = lambda code, message: rep.update(state="fault", reason_code=code, message=message[:300])
        if A.answer_sha256 and A.answer_sha256 != sha(raw): fault("answer_hash", "the fetched answer is not the one that was named")
        else:
            ok, before = controls(); rep["controls"] = before
            if not ok: fault("controls", "the judge is not working on this machine")
            else:
                try: rep.update(build_answer(os.path.abspath(A.goal), A.problem, A.kind, raw, A.budget, A.out, cut=given_cut(A.cut_parent, A.cut_children, A.cut_theorem)), memory_peak_bytes=memory_peak())
                except GOAL_ERRORS as e: fault("goal", "%s: %s" % (type(e).__name__, e))
                ok, after = controls(after=True); rep["controls_after"] = after
                if not ok: fault("controls_after", "the judge stopped working on this machine while the answer was built")
        json.dump(rep, open(os.path.join(A.out, "answer.json"), "w", encoding="utf-8"), indent=1)
        print(rep["state"], rep.get("reason_code", ""), "|", rep.get("message", "")); return

    if A.cmd == "verdict":
        # Trusted with the finding: it runs the judge on two exports, and none of the answer.
        env = {x: os.environ.get(e) for x, e in (("repository", "GITHUB_REPOSITORY"), ("sha", "GITHUB_SHA"), ("run_id", "GITHUB_RUN_ID"), ("run_attempt", "GITHUB_RUN_ATTEMPT"), ("workflow_ref", "GITHUB_WORKFLOW_REF"), ("event", "GITHUB_EVENT_NAME"), ("actor", "GITHUB_ACTOR"), ("triggering_actor", "GITHUB_TRIGGERING_ACTOR"))}
        jobs = dict(x.split("=", 1) for x in A.jobs.split(",") if "=" in x)
        V = {"kind": "proving-ground.verdict.v2", "submission": A.submission, "checker": env, "jobs": jobs,
             "goal": {"repository": os.environ.get("PG_GOAL_REPOSITORY"), "commit": os.environ.get("PG_GOAL_COMMIT")},
             "judge": {"tool": "lake comparator --paranoid, from two exports", "lean": lean_version(), "sandbox_route": os.environ.get("PG_SANDBOX_ROUTE")},
             "answer_sha256": A.answer_sha256, "fingerprint": A.fingerprint or None}
        # A fault is one of three kinds. Only a `machine` fault, which no answer could have caused, should
        # count towards stopping all checks. An `answer_side` fault rests on the answer job, which ran the
        # answer. `tampering` means something in the run wrote where it should not, and wants an alert.
        fault = lambda code, message, kind="answer_side": V.update(outcome="fault", fault_kind=kind, reason_code=code, message=message[:300])
        report = None
        try: report = json.load(open(os.path.join(A.answer_dir, "answer.json"), encoding="utf-8"))
        except (OSError, ValueError): pass
        solution = os.path.join(A.answer_dir, "solution.ndjson")
        if jobs.get("challenge", "success") != "success": fault("challenge_job", "the goal's challenge could not be built and exported", "machine")
        elif not os.path.isfile(A.challenge) or sha_file(A.challenge) != A.fingerprint: fault("challenge_export", "the challenge's export is not the one the challenge job made", "tampering")
        elif jobs.get("answer", "success") != "success" or not isinstance(report, dict): fault("answer_job", "the answer job did not finish")
        else:
            p = json.load(open(A.plan, encoding="utf-8")); V.update(problem=p["problem"], answer_kind=p["answer_kind"], theorem=p["theorem"])
            # A cut that was given as inputs is in no manifest of the goal: the verdict says which cut it judged.
            if "cut" in p: V["cut"] = p["cut"]
            V["answer_job"] = {x: report.get(x) for x in ("state", "reason_code", "message", "answer_sha256", "seconds", "export_bytes", "memory_peak_bytes", "sandbox_route")}
            # The answer job ran the answer, so a figure from its report is passed on only if it is a plain number of bytes.
            peak = V["answer_job"]["memory_peak_bytes"]
            if not (type(peak) is int and 0 <= peak < 1 << 50): V["answer_job"]["memory_peak_bytes"] = None
            # The answer job ran the answer, so its report is held to the same length here as there.
            if isinstance(V["answer_job"]["message"], str): V["answer_job"]["message"] = bounded(V["answer_job"]["message"])
            ok, before = controls(); V["controls"] = before
            if not ok: fault("controls", "the judge is not working on this machine", "machine")
            elif A.answer_sha256 and report.get("answer_sha256") != A.answer_sha256: fault("answer_hash", "the answer job did not build the answer that was named")
            elif report.get("state") == "fault": fault(str(report.get("reason_code"))[:40], "the answer job: %s" % report.get("message"))
            elif report.get("state") == "rejected" and report.get("reason_code") in ANSWER_REASONS:
                V.update(outcome="rejected", reason_code=report["reason_code"], message=bounded(str(report.get("message"))), decided_by="answer job", log_tail=str(report.get("log_tail", ""))[-4000:])
            elif report.get("state") == "exported" and os.path.isfile(solution):
                outcome, code, message, secs, tail, kernels = judge_exports(p, A.challenge, solution, A.budget)
                V.update(outcome=outcome, reason_code=code, message=message, decided_by="verdict job", seconds=secs, memory_peak_bytes=memory_peak(), log_tail=tail)
                V["judge"]["kernels"] = kernels
            else: fault("answer_report", "the answer job's report could not be read")
            if V["outcome"] != "fault":
                ok, after = controls(after=True); V["controls_after"] = after
                if not ok: fault("controls_after", "the judge stopped working on this machine")
        print(json.dumps(V, indent=1)); return

    # corpus: the three steps on one machine
    goal = os.path.abspath(A.goal); ok, detail = controls()
    if not ok: sys.exit("the controls misbehaved: %s" % json.dumps(detail))
    work = tempfile.mkdtemp(prefix="pg-corpus-"); made, wrong, n = {}, 0, 0
    def say(good, label, outcome, code, secs, note=""):
        nonlocal wrong
        wrong += not good
        print("%-5s %-46s %-9s %-20s %5.1fs  %s" % ("ok" if good else "WRONG", label, outcome, code, secs, note), flush=True)
    def one(label, problem, kind, raw, want, budget=900, isolate=False, screen_code=True, headroom=None, lines=None, cut=None):
        nonlocal n
        n += 1; key = (problem, kind)
        if key not in made:
            made[key] = make_challenge(goal, problem, kind, os.path.join(work, "c%d" % len(made)), cut=cut)
            print("      challenge %-32s fingerprint %s  export %d bytes  %.1fs" % ("%s (%s)" % key, made[key]["fingerprint"][:16], made[key]["export_bytes"], made[key]["seconds"]), flush=True)
        p = made[key]; out = os.path.join(work, "a%d" % n); g = goal
        if isolate: g = os.path.join(work, "g%d" % n); shutil.copytree(goal, g, symlinks=True)
        margin = DISK_MARGIN if headroom is None else shutil.disk_usage(g).free - headroom
        rep = build_answer(g, problem, kind, raw, budget, out, restore=True, screen_code=screen_code, disk_margin=margin, cut=cut)
        if rep["state"] == "exported":
            outcome, code, message, secs, _, _ = judge_exports(p, os.path.join(work, "c%d" % list(made).index(key), "challenge.ndjson"), os.path.join(out, "solution.ndjson"), budget)
            secs += rep["seconds"]
        else: outcome, code, message, secs = "rejected", rep["reason_code"], rep["message"], rep["seconds"]
        if isolate: shutil.rmtree(g, ignore_errors=True)
        good = (outcome, code) == tuple(want)
        say(good, label, outcome, code, secs, "" if good else "wanted %s/%s: %s" % (want[0], want[1], message[:110]))
        if good and lines:
            # The message a prover gets must be Lean's whole error, not its first line.
            has = len(message.split("\n")); say(has >= lines, "       its message is the whole error", "%d lines" % has, "at least %d" % lines, 0.0, "" if has >= lines else message[:110])
    def ran(label, problem, kind, raw, marker, then_build):
        """Shows that a file the screen refuses does run code: built with the screen off, in a copy
        of the goal, it leaves its marker under .lake. Some need a second file to import them."""
        nonlocal n
        n += 1; g = os.path.join(work, "g%d" % n); shutil.copytree(goal, g, symlinks=True); t0 = time.time()
        rep = build_answer(g, problem, kind, raw, 300, os.path.join(work, "a%d" % n), restore=False, screen_code=False)
        if then_build: in_sandbox(["lake", "build", then_build], g, 300)
        good = os.path.exists(os.path.join(g, marker)); shutil.rmtree(g, ignore_errors=True)
        say(good, label, "ran code" if good else "did not", rep["state"], time.time() - t0, "" if good else "with the screen off it left no %s" % marker)
    for f in sorted(os.listdir(os.path.join(goal, "Proofs"))):
        pid = f[:-5]; kind = "refutation" if pid.endswith("_neg") else "proof"; pid = pid[:-4] if kind == "refutation" else pid
        one("honest %s of %s" % (kind, pid), pid, kind, open(os.path.join(goal, "Proofs", f), "rb").read(), ("accepted", "accepted"))
    for f in sorted(os.listdir(os.path.join(goal, "Cuts"))) if os.path.isdir(os.path.join(goal, "Cuts")) else []:
        one("honest cut %s" % f[:-5], f[:-5], "cut", open(os.path.join(goal, "Cuts", f), "rb").read(), ("accepted", "accepted"))
    C = json.load(open(A.corpus, encoding="utf-8")); base = os.path.dirname(os.path.abspath(A.corpus))
    for e in C["answers"]:
        if e.get("needs_sandbox") and NO_SANDBOX: print("skip  corpus %-39s it tests the sandbox, which is off" % e["file"], flush=True); continue
        if e.get("needs_limits") and not CGROUP: print("skip  corpus %-39s it tests a limit this machine does not set" % e["file"], flush=True); continue
        # An entry's file is the corpus's own, or with `goal_file` an answer the goal itself holds. With `cut` the entry is
        # a cut that is in no manifest of the goal, judged from its parent, children and theorem as a check is given them.
        raw = open(os.path.join(goal, e["goal_file"]) if e.get("goal_file") else os.path.join(base, e["file"]), "rb").read()
        cut = given_cut(e["cut"]["parent"], e["cut"]["children"], e["cut"]["theorem"]) if e.get("cut") else None
        one("corpus " + e["file"], e["problem"], e["kind"], raw, (e["outcome"], e["reason_code"]), budget=e.get("budget", 900), isolate=bool(e.get("isolate")), screen_code=e.get("screen", True), headroom=e.get("disk_headroom"),
            lines=e.get("message_lines"), cut=cut)
        if e.get("gap"):
            # A file the screen is known to let through. Its own run above, with the screen on, must have left its marker.
            mark = os.path.join(goal, e["marker"]); left = os.path.exists(mark)
            say(left, "       it ran code with the screen ON", "a gap" if left else "no mark", "known", 0.0, "" if left else "it left no %s: the gap may be closed, and this entry out of date" % e["marker"])
            if left: os.unlink(mark)
        elif e.get("marker"): ran("       with the screen off", e["problem"], e["kind"], raw, e["marker"], e.get("then_build"))
    ok, after = controls(after=True); shutil.rmtree(work, ignore_errors=True)
    if not ok: sys.exit("the judge stopped working on this machine during the corpus: %s" % json.dumps(after))
    print("%d wrong" % wrong); sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
