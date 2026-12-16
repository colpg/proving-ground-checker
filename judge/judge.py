#!/usr/bin/env python3
"""judge.py controls [--expect-fault]
judge.py challenge --goal DIR --problem ID --kind KIND --out DIR [--cut-parent ID --cut-children ID,ID,... --cut-theorem NAME]
                   [--new-children JSON --bundle FILE --answer-sha256 HEX]
judge.py answer --goal DIR --problem ID --kind KIND --answer FILE --out DIR [--answer-sha256 HEX] [--budget SECONDS]
                [--cut-parent ID --cut-children ID,ID,... --cut-theorem NAME] [--new-children JSON] [--answer-form modules]
judge.py verdict --plan FILE --fingerprint HEX --challenge FILE --answer-dir DIR [--jobs challenge=RESULT,answer=RESULT]
                 [--submission ID] [--answer-sha256 HEX] [--budget SECONDS]
                 [--kind KIND --problem ID --cut-parent ID --cut-children ID,ID,... --cut-theorem NAME --new-children JSON]
                 [--answer-form modules]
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

A challenge imports the module that declares its problem's statement: the `module` that the problem's manifest
names, which must be the goal's statements module or a module below it, or with none the goal's statements module.
A cut's challenge imports the module of its parent and the modules of its children, each once. A `module` in a
cut's own manifest is not read here: a cut's challenge imports what declares its statements and nothing else.

A cut is judged from its manifest in the goal, proving-ground/cuts/<id>.toml. A cut that was proposed from outside
the goal's repository is in no manifest: its parent, its children and its theorem's name are then given with the three --cut options, and the
problem's id must name no cut of the goal's own. Everything else is as for a cut of the goal's: the hypotheses
are the children's statements in the order given, the conclusion is the parent's, and the answer is Cuts/<id>.lean.

A trial (kind `cut_trial`) judges a cut that was proposed with children the goal does not have yet, before anybody
takes it into the goal. It admits nothing anywhere: its verdict is all there is. The cut is given as above, and
--new-children names, for each child that is no problem of the goal, the Lean name of its statement. The answer is
a bundle, one JSON object with the proposal's three texts: `statements`, `library` (or null) and `implication`.
The challenge step and the answer step each work in a goal from which Problems/, Proofs/ and Cuts/ have been taken
out, and each makes the trial's challenge in the same way. The cut's challenge is first built without its new
children, which is the control: if that fails, the failure is the goal's. Then the library and the statements are
written as Cuts/<id>/Library.lean and Cuts/<id>/Statements.lean, beside where the implication goes, and built, and
the challenge is built over them: a cut's challenge that also imports Cuts.<id>.Statements, a new child's hypothesis
being the name given for it. The theorem is ProvingGround.Cuts.<id>. The goal's own statements are exported from the
control and again from the challenge, and the two exports must be the same bytes. The answer step then builds the
implication as a cut's. The verdict of a trial rests on the challenge's export, not on its text: the theorem must
have exactly the type S1 → ... → Sn → P there, each a bare constant of the expected name, or the trial is rejected.

An answer may come in several files (--answer-form modules): the file that declares the theorem, and modules of
its own that it imports. Only a proof or a refutation may, and only of a problem whose manifest asks for it with a
table `[answer]`, which says how many modules an answer may bring (`modules`, 1 to 1,000) and may ask for a longer
budget (`budget_seconds`, 1,501 to 18,000). What is fetched is then a bundle: one JSON object {"answer": text,
"modules": {name: text}} in its one form, the keys sorted, no spaces, nothing escaped that JSON does not make it
escape, as UTF-8. Its SHA-256 is the answer's. A module is named below the answer's own module, Proofs.<problem>.
or Proofs.<problem>_neg. for a refutation, with one to eight parts below it, and its file is its name's path. So no
module can take the place of a file of the goal's, of a challenge or of another answer. Each module goes through the
form screen as a trial's library does, and the answer's file as an answer. The answer step takes out whatever the
goal holds under the answer's own module, writes the files, and builds the answer's module and every module of the
bundle, in one budget. The export and the verdict are as for any answer: one export, of the answer's module, judged
against the challenge's, which was made with no file of the answer present.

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
ANSWER_REASONS = ("build_failed", "theorem_missing", "export_failed", "timeout", "resource_limit", "runs_code", "too_large", "not_utf8", "hidden_characters",
                  # The two a trial adds. The answer step makes the trial's challenge itself, before it builds the implication.
                  "statements_do_not_build", "challenge_altered",
                  # The two an answer in several files adds: a module's name, and how many modules there are.
                  "module_name", "too_many_modules")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
ID = re.compile(r"[a-z][a-z0-9_]{0,62}")
GIVEN_CUT_CHILDREN = (1, 12)   # how many children a cut may have when it is given as inputs and is in no manifest
MAX_NAME = 200                 # characters of a theorem's name that is given as an input
TRIAL_THEOREM = "ProvingGround.Cuts.%s"   # the name of a trial's theorem, from the cut's id
MAX_NEW_CHILDREN = 5000        # characters of the input that names a trial's new children
BUNDLE = ("statements", "library", "implication")   # the texts a trial's bundle holds
# An answer in several files.
FORMS = ("", "modules")        # how an answer arrives: one file, or a bundle of the answer's file and its modules
MAX_BUNDLE = 8 << 20           # bytes of such a bundle
MAX_MODULES = 1000             # modules one answer may bring, whatever its problem's manifest asks for
MODULE_DEPTH = 8               # parts a module's name may have below the answer's own module
SEGMENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,62}")   # one part of a module's name
LEVEL_BUDGET = 1500            # seconds: the longest budget a check has unless the problem's manifest asks for more
MAX_BUDGET = 18000             # seconds: the longest budget a manifest may ask for, and a check may be given
# Measured on a hosted machine of four processors and 16 GB, 2026-12-06, on an answer of 796 modules and 6.7 MB:
# with four modules building at one time the build was killed for memory at 10 GiB; with two at one time it built
# and exported in 5,728 s. Lake builds as many modules at one time as Lean has threads, and LEAN_NUM_THREADS sets that.
MODULE_THREADS = 2
TAKEN_OUT = ("Problems", "Proofs", "Cuts")          # what a trial's goal must not hold: every challenge and every answer
EXPORT_FORMAT = "3."           # the versions of lean4export's format that the reader of a trial's challenge knows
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
# What a trial's library and its statements may not hold beside that: the commands that define notation. An answer
# may keep them. The same lexical rule, on the raw text.
DEFINES_NOTATION = (("a command that defines notation", W("notation", "infix", "infixl", "infixr", "prefix", "postfix", "binder_predicate")),)
# A name an answer's file may hold that stands in place of a proof. Lean's judge reads the axiom closure of the
# target and nothing else of the file, so a file that declares one of these and does not rest on it is accepted, and
# the declaration then stands in the goal's repository for what a later text wants to say. This is file hygiene and
# no part of the finding: it names what the text holds, and the answer is judged exactly as it would be without it.
# Each rule is its name, its pattern, and the constant that reaches the target's closure when the thing it
# introduces is used. `sorry` and `admit` give `sorryAx` and `native_decide` gives `Lean.ofReduceBool`; an `axiom`
# gives its own name, which is the group its pattern keeps. Read from the raw text, comments included, as the screen
# reads it. There are four: an `unsafe` declaration is not among them, because the screen refuses the word `unsafe`
# everywhere in a file it reads (`RUNS_CODE`, "a name that reaches the system or the elaborator"), so a file that
# holds one is rejected as `runs_code` before this rule could see it, and the rule is off where the screen is off.
HYGIENE = (
    ("unused_axiom_declaration", re.compile(r"^[^\S\n]*(?:private\s+|protected\s+)?axiom\s+([^\s:({[]+)", re.M), 1),
    ("unused_sorry", re.compile(W("sorry")), "sorryAx"),
    ("unused_admit", re.compile(W("admit")), "sorryAx"),
    ("unused_native_decide", re.compile(W("native_decide")), "Lean.ofReduceBool"),
)
MAX_HYGIENE = 20             # findings a report carries: a file with more has told its reader enough
# The target's export is read again for this rule, and that read is the one cost it has. Measured on a synthetic
# export of lean4export's shape, through `json.loads` as the rule reads it: 128 MiB took 16.8 s and 166 MiB of
# memory, 300 MiB took 30.1 s and 352 MiB, so about 0.11 s and 1.2 MiB of peak memory for each MiB of export. Above
# this ceiling the export is not read and the rule claims nothing: the largest export the checker has been seen to
# read is 68 MB, and a read at the ceiling costs about 17 s of a budget in the hundreds of seconds.
MAX_HYGIENE_EXPORT = 128 << 20
# The blocks that give a declaration its full name. `namespace A.B` opens two parts, `end` closes the innermost
# block whatever it is, and a `section` or a `mutual` block names nothing: a declaration inside one keeps the
# namespace it was already in.
BLOCK = re.compile(r"^[^\S\n]*(namespace|section|mutual|end)(?![A-Za-z0-9_'.])[ \t]*([A-Za-z0-9_'.]*)")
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


def in_sandbox(cmd, goal, timeout, stdout_to=None, watch=None, threads=None):
    """A command on the goal with no network, a read-only system, an empty home and a process space
    of its own. It can write only the goal's .lake directory. The arguments are the ones Lean's own
    judge gives bwrap (Lake/CLI/Check.lean in the 4.36.0 release).

    The writable .lake holds .lake/packages too, so an answer can rewrite a dependency's compiled
    files for its own build. That is harmless only while two things stay true. The verdict step
    replays everything in the export against a challenge export the answer never touched. And once
    an answer has been built, nothing outside the sandbox runs `lake` in that goal directory:
    whatever did would run what the answer left there.

    Where setup.sh made a control group, the command runs inside it, so that an answer cannot take
    all of the machine's memory or fill its process table.

    With `threads`, Lean is given that many threads, and Lake then builds that many modules at one time."""
    env = {"PATH": os.environ["PATH"], "LEAN_ABORT_ON_PANIC": "1"}
    if threads: env["LEAN_NUM_THREADS"] = str(int(threads))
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
    # A machine on which Lean was never installed cannot judge. That is a fault with a name, written into a verdict
    # like any other, and not a traceback that leaves the run with no verdict at all.
    try: rc, out, err, _ = comparator(CONTROLS, "Challenge", solution, "Control.two_plus_two", STANDARD_AXIOMS, CONTROL_SECONDS)
    except FileNotFoundError as e: return ["fault", "fault", ("a program the judge runs is not on this machine: %s" % e.filename)[:300]]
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


def module_of(stm, m):
    """The module that declares a problem's statement, which is the module its challenge imports: the `module` the
    problem's manifest names, or with none the goal's statements module `stm`. A module that is named must be the
    statements module or a Lean name below it. So no manifest can make a challenge import a challenge, an answer
    or another library."""
    mod = m.get("module")
    if mod is None: return stm
    assert isinstance(mod, str) and NAME.fullmatch(mod) and (mod == stm or mod.startswith(stm + ".")), "the module of %s is not %s or a Lean name below it: %r" % (m.get("id"), stm, mod)
    return mod


def asks(m):
    """What a problem's manifest asks for an answer, from its table `[answer]`: {"budget_seconds", "modules"}, each a
    number or None. A manifest with no such table asks for nothing. Raises AssertionError for a table that is not
    one: a key it does not know, or a number outside what may be asked."""
    a = m.get("answer")
    if a is None: return {"budget_seconds": None, "modules": None}
    assert isinstance(a, dict), "`[answer]` in the manifest of %s is not a table" % m.get("id")
    assert set(a) <= {"budget_seconds", "modules"}, "`[answer]` in the manifest of %s has a key that is not `budget_seconds` or `modules`" % m.get("id")
    out = {}
    for key, low, high in (("budget_seconds", LEVEL_BUDGET + 1, MAX_BUDGET), ("modules", 1, MAX_MODULES)):
        n = a.get(key)
        assert n is None or (type(n) is int and low <= n <= high), "`answer.%s` in the manifest of %s is not a whole number from %d to %d" % (key, m.get("id"), low, high)
        out[key] = n
    return out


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


def once(pairs):
    """A JSON object as a map, refused if it gives a key twice: which of the two counted would be its reader's choice."""
    made = dict(pairs)
    assert len(made) == len(pairs), "a key is given twice"
    return made


def given_trial(problem, parent, children, theorem, new_children):
    """The trial that a check's inputs describe: a cut that is in no manifest of the goal, with children that are in
    none either. `new_children` gives each such child the Lean name of its statement, as the JSON text of the input
    or as a map. The theorem's name is not free: it is ProvingGround.Cuts.<the cut's id>. Returns the cut as
    given_cut() does, with `new_children` in the children's order. Raises AssertionError for what cannot be a
    trial. It reads no goal: whether the other children are problems of a goal is for plan() to say."""
    c = given_cut(parent, children, theorem)
    assert c is not None, "a trial names its parent, its children and its theorem"
    assert isinstance(problem, str) and ID.fullmatch(problem), "not an identifier: %r" % (problem,)
    assert c["theorem"] == TRIAL_THEOREM % problem, "a trial's theorem is %s" % (TRIAL_THEOREM % problem)
    if isinstance(new_children, str):
        assert len(new_children) <= MAX_NEW_CHILDREN, "new_children is longer than %d characters" % MAX_NEW_CHILDREN
        try: new_children = json.loads(new_children, object_pairs_hook=once)
        except (ValueError, RecursionError): raise AssertionError("new_children is not JSON") from None
    assert isinstance(new_children, dict) and new_children, "new_children is not a map that names a new child"
    for k, v in new_children.items():
        assert isinstance(k, str) and k in c["children"], "a new child is not one of the cut's children: %r" % (k,)
        assert isinstance(v, str) and len(v) <= MAX_NAME, "the statement of the new child %s is not a name" % k
        lean_name(v)
    return dict(c, new_children={k: new_children[k] for k in c["children"] if k in new_children})


def plan(goal, problem, kind, cut=None):
    """What to judge, written from the names in the goal's manifests and nothing else. `cut` is a cut that is in no
    manifest, as given_cut() returns it: then the cut's parent, children and theorem are taken from it, and the
    statements still from the manifests of the problems it names. For a trial it is what given_trial() returns:
    a child it names as new must be no problem of the goal, and its statement is the name given for it."""
    g = tomllib.load(open(os.path.join(goal, "proving-ground", "goal.toml"), "rb"))
    stm, axioms = lean_name(g["statements"]), [lean_name(a) for a in g["permitted_axioms"]]
    mk = lambda cm, text, sm, rel, th: {"problem": problem, "answer_kind": kind, "challenge_module": cm, "challenge_text": text, "solution_module": sm, "answer_path": rel, "theorem": th, "axioms": axioms}
    assert cut is None or kind in ("cut", "cut_trial"), "a cut's parent, children and theorem are given only with a cut"
    if kind in ("proof", "refutation"):
        p = manifest(goal, "problems", problem); th, st, mod = lean_name(p["theorem"]), lean_name(p["statement"]), module_of(stm, p)
        # What the manifest asks for an answer goes into the plan only where it asks: every other plan is as it was.
        asked = {k: v for k, v in asks(p).items() if v is not None}; more = {"asks": asked} if asked else {}
        if kind == "refutation":
            assert p["kind"] == "settle", "only a settle problem can be refuted"
            return dict(mk("Problems.%s_neg" % problem, "import %s\n\ntheorem %s_neg : ¬ %s := sorry\n" % (mod, th, st), "Proofs.%s_neg" % problem, "Proofs/%s_neg.lean" % problem, th + "_neg"), **more)
        return dict(mk("Problems." + problem, "import %s\n\ntheorem %s : %s := sorry\n" % (mod, th, st), "Proofs." + problem, "Proofs/%s.lean" % problem, th), **more)
    assert kind in ("cut", "cut_trial"), "unknown kind of answer: %r" % kind
    trial = kind == "cut_trial"; new = {}
    if trial:
        assert isinstance(cut, dict), "a trial is given by its parent, its children, its theorem and its new children"
        c = given_trial(problem, cut.get("parent"), cut.get("children"), cut.get("theorem"), cut.get("new_children")); new = c["new_children"]
    elif cut is None: c = manifest(goal, "cuts", problem)
    else:
        # Read again here, so that nothing reaches a challenge's text that given_cut() would have refused.
        assert not cut.get("new_children"), "new children are given only with a trial"
        c = given_cut(cut.get("parent"), cut.get("children"), cut.get("theorem"))
        assert c is not None and ID.fullmatch(problem), "not an identifier: %r" % problem
    if cut is not None: assert not os.path.lexists(os.path.join(goal, "proving-ground", "cuts", problem + ".toml")), "the goal has a cut of its own under the id %s" % problem
    for k in new: assert not os.path.lexists(os.path.join(goal, "proving-ground", "problems", k + ".toml")), "the goal has a problem of its own under the id %s" % k
    above = manifest(goal, "problems", c["parent"]); parent = lean_name(above["statement"])
    below = [None if k in new else manifest(goal, "problems", k) for k in c["children"]]
    names = [lean_name(new[k]) if m is None else lean_name(m["statement"]) for k, m in zip(c["children"], below)]
    # What the cut's challenge imports: the module of its parent and the modules of its children that are problems of
    # the goal, each once, the parent's first and then in the children's order. With no `module` in a manifest that
    # is the goal's statements module alone.
    mods = list(dict.fromkeys([module_of(stm, above)] + [module_of(stm, m) for m in below if m is not None]))
    text = lambda imports, hyps: "".join("import %s\n" % m for m in imports) + "\ntheorem %s %s : %s := sorry\n" % (lean_name(c["theorem"]), " ".join("(h%d : %s)" % (i + 1, h) for i, h in enumerate(hyps)), parent)
    made = mk("Problems.cut_" + problem, text(mods + (["Cuts.%s.Statements" % problem] if trial else []), names), "Cuts." + problem, "Cuts/%s.lean" % problem, lean_name(c["theorem"]))
    # A cut that was given is in no manifest, so the plan itself says which cut this is.
    if cut is not None: made["cut"] = c
    # A trial's plan also says which type its theorem must have in the challenge's export, and holds the control:
    # the same challenge without the new children, which is written from the goal's manifests alone.
    if trial: made.update(trial={"hypotheses": names, "conclusion": parent}, control_text=text(mods, [h for k, h in zip(c["children"], names) if k not in new]))
    return made


def export_command(module, p, roots=None):
    """Lean's own exporter on one module: the theorem, the axioms, and all they reach. With `roots`, those
    constants stand in the theorem's place."""
    return ["lake", "env", "leanexport", module, "--"] + (QUOT if "Quot.sound" in p["axioms"] else []) + (roots or [p["theorem"]]) + p["axioms"] + PRIMITIVES


def export(goal, module, p, path, timeout=900, watch=None):
    return in_sandbox(export_command(module, p), goal, timeout, stdout_to=path, watch=watch)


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


def make_challenge(goal, problem, kind, out, seconds=1500, cut=None, bundle=None, screen_code=True):
    """The challenge step. Returns the plan with the fingerprint; the export is <out>/challenge.ndjson.
    Any failure here is the goal's, and raises. A goal check, which makes every challenge of a goal
    in one job, gives `seconds` to keep the whole of it inside its time limit.

    A trial's challenge is built over the library and the statements in `bundle`, the bytes of the trial's
    bundle, so there a failure may be the proposal's. This step only makes the challenge or raises: the answer
    step makes the same challenge in the same way, and names the reason."""
    p = plan(goal, problem, kind, cut); t0 = time.time(); os.makedirs(out, exist_ok=True); exp = os.path.join(out, "challenge.ndjson")
    if "trial" in p:
        texts, refusal = read_bundle(bundle)
        def step(cmd, stdout_to=None):
            # One time limit covers everything a trial's challenge takes.
            rc, o, e, _ = in_sandbox(cmd, goal, max(1, seconds - (time.time() - t0)), stdout_to=stdout_to)
            return rc, o + e, None
        refusal = refusal or trial_challenge(goal, p, texts, exp, step, screen_code)
        assert refusal is None, "the trial's challenge could not be made (%s): %s" % (refusal[0], refusal[1][:300])
        return dict(p, fingerprint=sha_file(exp), export_bytes=os.path.getsize(exp), seconds=round(time.time() - t0, 1))
    path = os.path.join(goal, p["challenge_module"].replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(path), exist_ok=True); open(path, "w", encoding="utf-8").write(p["challenge_text"])
    rc, o, e, _ = in_sandbox(["lake", "build", p["challenge_module"]], goal, seconds)
    assert rc == 0, "the challenge does not build (exit %s): %s" % (rc, first_error(o + e, (o + e).strip()[-300:]))
    rc, _, e, _ = export(goal, p["challenge_module"], p, exp, timeout=min(900, seconds))
    assert rc == 0, "the challenge could not be exported (exit %s): %s" % (rc, e.strip()[-300:])
    return dict(p, fingerprint=sha_file(exp), export_bytes=os.path.getsize(exp), seconds=round(time.time() - t0, 1))


def runs_code(text, rules=RUNS_CODE):
    """The first thing in a file that would run code while it builds, as (what it is, the text, its line), or None."""
    found = []
    for what, pattern in rules:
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


def export_names(path):
    """Every name an export of the target declares, as the parts of the name joined by `.`; None when the export
    cannot be read. Lean's exporter writes the constants its roots reach, so a name that is not here is not in the
    target's closure: an axiom a file declares and does not use is absent, which is what `hanging()` reads. It reads
    lean4export's format 3 as `altered()` does, and passes nothing it has not read."""
    names, out, at = [None], set(), 0
    def whole(i):
        parts = []
        while i: i, part = names[i]; parts.append(str(part))
        return ".".join(reversed(parts))
    def declare(x):
        """Every name a declaration gives: the number under each key `name`, at any depth, as `altered()` reads them."""
        if isinstance(x, dict):
            for k, v in x.items(): out.add(whole(v)) if k == "name" and type(v) is int else declare(v)
        elif isinstance(x, list):
            for v in x: declare(v)
    try:
        with open(path, encoding="utf-8", newline="\n") as f:
            for at, line in enumerate(f, 1):
                o = json.loads(line, object_pairs_hook=once); assert isinstance(o, dict) and o
                if at == 1: continue
                # A name is a part after the name before it: a string, or a number written as `num`.
                if len(o) == 2 and "in" in o and type(o["in"]) is int:
                    v = o["str"] if "str" in o else o["num"]
                    names.append((v["pre"], v["str"] if "str" in o else v["i"]))
                elif len(o) == 1: (_, d), = o.items(); declare(d)
    except (OSError, ValueError, AssertionError, KeyError, IndexError, TypeError, StopIteration, AttributeError):
        return None
    return out if at else None


def code_only(text):
    """The text with its comments and its string and character literals blanked to spaces, its line breaks kept, so
    that a reader of what a file's blocks are sees only what Lean reads as commands. None when a block comment is left
    open, since then the rest of the text is inside it and its blocks cannot be read.

    The rule's own scan of the text is not this: it reads the raw text, comments included, because a word in a comment
    is still a word a reader of the file sees. This is for a reader of structure, where a `namespace` written inside a
    comment or a string is not a namespace and would put a declaration under a name Lean never gave it."""
    out, i, n = [], 0, len(text)
    blank = lambda piece: "".join("\n" if c == "\n" else " " for c in piece)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i); j = n if j < 0 else j
            out.append(blank(text[i:j])); i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j): depth, j = depth + 1, j + 2
                elif text.startswith("-/", j): depth, j = depth - 1, j + 2
                else: j += 1
            if depth: return None
            out.append(blank(text[i:j])); i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n: return None
            out.append(blank(text[i:j + 1])); i = j + 1
        elif (text[i] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?"))
              and i + 2 < n and (text[i + 2] == "'" or text.startswith("\\", i + 1))):
            j = i + 1
            while j < n and text[j] != "'":
                j += 2 if text[j] == "\\" else 1
            out.append(blank(text[i:j + 1])); i = j + 1
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def namespaces(text):
    """The namespaces each line of a text stands in, as a list indexed by the line's number, or None when the text's
    blocks cannot be placed: a bare `end` with nothing open, or an `end` that names a block other than the ones on top.
    Comments and literals are read as Lean reads them: a `namespace` inside one is no namespace (`code_only`).
    A declaration's full name is then the namespaces it stands in and its own name, and this rule names nothing for
    that text, because a name it cannot place is a name it cannot say is unused. Read lexically, from the start of
    each line, as the screen reads a file.

    Lean opens one level for each part of a dotted name, so `namespace A.B` opens `A` then `B`, and an `end` with a
    dotted name closes as many levels as it has parts: `end B` leaves `A` open, and `end A.B` closes both. A
    `section` or a `mutual` block takes a level that names nothing and closes on a bare `end` or on its own name.
    Levels left open at the end of the file are no error: Lean accepts `namespace A.B ... end B`."""
    text = code_only(text)
    if text is None: return None
    frames, per, bad = [], [], False
    for line in text.split("\n"):
        m = BLOCK.match(line)
        if m:
            kind, arg = m.group(1), m.group(2)
            parts = tuple(arg.split(".")) if arg else ()
            if kind == "namespace":
                if not parts: bad = True; break
                frames.extend(("namespace", p) for p in parts)
            elif kind == "end":
                if not frames or len(parts) > len(frames): bad = True; break
                if not parts: frames.pop()
                elif tuple(name for _, name in frames[-len(parts):]) == parts: del frames[-len(parts):]
                elif frames[-1][1] == ".".join(parts): frames.pop()
                else: bad = True; break
            else: frames.append((kind, arg or None))
        per.append(tuple(name for kind, name in frames if kind == "namespace"))
    return None if bad else per


def private_name(name):
    """What declaration a private constant is named for, from Lean's mangling `_private.<module>.<index>.<name>`: the
    parts after the module's path and its numeric index, which is the first part that is a number. None for a name that
    is not a private one. So a private declaration of `A.spare` is `_private.Example.Probe.0.A.spare` and not
    `_private.Proofs.xor2_le_4.0.B.spare`, which is another constant."""
    if not name.startswith("_private."): return None
    parts = name.split(".")[1:]
    for i, part in enumerate(parts):
        if part.isdigit(): return ".".join(parts[i + 1:]) or None
    return None


def hanging(text, names):
    """What a file holds that stands in place of a proof and that the target does not rest on, as a list of
    {"rule", "name", "line", "text"} in the order of the lines; empty when it holds none. `names` are the names the
    target's export declares, and with `names` None nothing is claimed: an export that cannot be read leaves the
    closure unknown, and a rule that decides nothing must not say an axiom is unused when it cannot see whether it is.

    A declaration is looked for by its full name, the namespaces its line stands in and its own name, so that a
    declaration of the same short name in another namespace cannot stand in for it. A `private` declaration is also
    looked for under the name Lean gives it, `_private.<module>.<index>.<name>`, and taken as used when the closure
    holds that mangling of its own full name and of no other. Where the text's blocks
    cannot be placed its full name is unknown, and then it is not named: this rule errs toward silence, and a file it
    cannot place is one Lean is likely to refuse before the rule is read at all.

    A name that is among them is in the target's closure, and Lean's judge refuses it as `illegal_axiom` on its own.
    This is for the rest, which the judge never sees. It decides nothing: whatever it finds, the answer keeps the
    finding it would have had, and this list is what a reviewer of the text is told."""
    if names is None: return []
    per, found, privates = namespaces(text), [], None
    for rule, pattern, keep in HYGIENE:
        for m in pattern.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            if isinstance(keep, int):
                short = m.group(keep)
                if per is None: continue
                name = short[len("_root_."):] if short.startswith("_root_.") else ".".join(per[line - 1] + tuple(short.split(".")))
                used = name in names
                if not used and "private" in m.group(0).split():
                    if privates is None: privates = set(map(private_name, (n for n in names if n.startswith("_private."))))
                    used = name in privates
            else: name, used = keep, keep in names
            if used: continue
            found.append({"rule": rule, "name": name, "line": line, "text": " ".join(m.group(0).split())[:60]})
    return sorted(found, key=lambda x: x["line"])


def findings(texts, exp):
    """What the rule names for an answer: [(file, text)] and the target's export. Nothing at all when it cannot read
    what it needs, because a rule that decides nothing must not cost an answer its finding: an export over
    MAX_HYGIENE_EXPORT is not read, and any failure of the read is nothing claimed. The export is read only where a
    text holds something a rule names, so an answer that holds none of it costs no more than the scan of its text."""
    try:
        if not any(hanging(text, ()) for _, text in texts): return []
        if os.path.getsize(exp) > MAX_HYGIENE_EXPORT: return []
        names = export_names(exp)
        if names is None: return []
        return [dict(h, file=f) for f, text in texts for h in hanging(text, names)][:MAX_HYGIENE]
    except Exception:
        return []


def screen(raw, theorem, code=True, overlay=False):
    """The form screen. Returns a reason for refusal, or None. Soundness never rests on it: the
    judge must hold with `code` off, and the corpus runs the files that attack the judge that way.
    With `overlay` the file is the library or the statements of a trial: it has no theorem to declare,
    and beside what an answer may not hold it may hold no command that defines notation. With `overlay`
    the word "module" it is a module of an answer in several files, which is held to the same."""
    if len(raw) > MAX_ANSWER: return "too_large", "the file is larger than %d bytes" % MAX_ANSWER
    try: text = raw.decode("utf-8")
    except UnicodeDecodeError: return "not_utf8", "the file is not valid UTF-8"
    if HIDDEN.search(text): return "hidden_characters", "the file holds direction-changing or zero-width characters"
    if not overlay and not declares(text, theorem): return "theorem_missing", "the file does not declare %s" % theorem
    hit = runs_code(text, RUNS_CODE + DEFINES_NOTATION if overlay else RUNS_CODE) if code else None
    rule = ("A module of an answer may run no code while it builds, and may define no notation" if overlay == "module" else
            "The library and the statements of a trial may run no code while they build, and may define no notation" if overlay else "An answer may run no code while it builds")
    if hit: return "runs_code", "line %d holds `%s`, %s. %s" % (hit[2], hit[1], hit[0], rule)
    return None


class NotABundle(Exception):
    """What a trial was given in its bundle's place is no bundle. A proposal's texts are inside the bundle, and the
    bundle is made by whoever serves it: so this is no rejection of the proposal."""


def read_bundle(raw):
    """A trial's bundle: one JSON object with the three texts of a cut proposal, `statements`, `library` and
    `implication`, each a text, the library a text or null. Returns (texts, None), each text as UTF-8 bytes and
    a library that is null as None, or (None, a refusal) for a bundle larger than one answer may be. The form
    screen then holds each text to that size by itself. Raises NotABundle for anything else."""
    if not isinstance(raw, bytes): raise NotABundle("a trial is given no bundle")
    if len(raw) > MAX_ANSWER: return None, ("too_large", "the bundle is larger than %d bytes" % MAX_ANSWER, "")
    try: b = json.loads(raw.decode("utf-8"), object_pairs_hook=once)
    except (ValueError, RecursionError, AssertionError): raise NotABundle("the bundle is not JSON that gives each key once") from None
    if not (isinstance(b, dict) and sorted(b) == sorted(BUNDLE) and isinstance(b["statements"], str) and isinstance(b["implication"], str) and (b["library"] is None or isinstance(b["library"], str))):
        raise NotABundle("the bundle does not hold exactly statements, library and implication, each a text, the library a text or null")
    # A text that cannot be written as UTF-8 goes on as bytes that are not UTF-8, which the form screen refuses.
    return {k: None if b[k] is None else b[k].encode("utf-8", "surrogatepass") for k in BUNDLE}, None


def one_form(answer, modules):
    """The bundle of an answer in several files, in its one form: the answer's text and {module name: text}. The
    judge never makes a bundle for a check: whoever serves the answer does. This is for the corpus and the tests, and
    it is what read_modules() holds a bundle to."""
    return json.dumps({"answer": answer, "modules": dict(modules)}, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")


def module_file(name):
    """The file of a module, from the goal's root: Proofs.x.Tables.T1 is Proofs/x/Tables/T1.lean."""
    return name.replace(".", "/") + ".lean"


def modules_refusal(stem, names, allowed, below=True):
    """Why the names of an answer's modules are refused as a set, as (reason code, message), or None. `stem` is the
    answer's own module below Proofs: the problem's id, or <id>_neg for a refutation. Every name must be
    Proofs.<stem>. and then one to MODULE_DEPTH parts, each a letter or `_` and then letters, digits or `_`: so the
    file of a module is inside Proofs/<stem>/, and nowhere else. Two names that differ only in case are refused, since
    a file system may not tell their files apart. And there may be no more of them than `allowed`, what the
    problem's manifest asks for, nor more than MAX_MODULES.

    `below` off drops the first rule and keeps the others: a name may then be any module's, made of such parts.
    Soundness must not rest on the rule, and the corpus tries the judge without it. No workflow turns it off."""
    prefix = "Proofs.%s." % stem; shown = lambda n: repr(n)[:80]
    folded = {}
    for name in sorted(names):
        if below and not name.startswith(prefix): return "module_name", "the module %s is not named below the answer's own module, %s" % (shown(name), prefix[:-1])
        parts = (name[len(prefix):] if below else name).split(".")
        if not all(SEGMENT.fullmatch(part) for part in parts): return "module_name", "%s is not a module's name: each part is a letter or `_`, then letters, digits or `_`, 63 characters at most" % shown(name)
        if below and len(parts) > MODULE_DEPTH: return "module_name", "the module %s has more than %d parts below %s" % (shown(name), MODULE_DEPTH, prefix[:-1])
        other = folded.setdefault(name.casefold(), name)
        if other != name: return "module_name", "the modules %s and %s differ only in case, which a file system may not tell apart" % (shown(other), shown(name))
    most = min(allowed, MAX_MODULES)
    if len(names) > most: return "too_many_modules", "the answer brings %d module%s, and this problem takes %s" % (len(names), "" if len(names) == 1 else "s", "at most %d" % most if most else "none: its manifest asks for none")
    return None


def read_modules(raw, theorem, stem, allowed, code=True, below=True):
    """The bundle of an answer in several files: one JSON object with `answer`, the text of the file that declares
    the theorem, and `modules`, a map of module names to texts. Returns (answer, modules, None), the answer as
    UTF-8 bytes and the modules as a map of names to bytes, or (None, None, a refusal) with the reason: a bundle
    larger than MAX_BUNDLE, a name or a number of modules that modules_refusal() refuses, a module that does not
    get through the form screen as a module, or an answer that does not get through it as an answer.

    Raises NotABundle for anything that is not such an object in its one form: the keys sorted at both levels, no
    spaces, nothing escaped that JSON does not make it escape, as UTF-8. Whoever serves the bundle makes it, so
    that is no rejection of the answer. One form means one hash for one answer: anyone can make the bundle again
    from the files and compare."""
    if not isinstance(raw, bytes): raise NotABundle("an answer in several files is given no bundle")
    if len(raw) > MAX_BUNDLE: return None, None, ("too_large", "the answer and its modules come to %d bytes as one bundle, more than %d" % (len(raw), MAX_BUNDLE))
    try: b = json.loads(raw.decode("utf-8"), object_pairs_hook=once)
    except (ValueError, RecursionError, AssertionError): raise NotABundle("the bundle is not JSON that gives each key once") from None
    if not (isinstance(b, dict) and sorted(b) == ["answer", "modules"] and isinstance(b["answer"], str) and isinstance(b["modules"], dict) and all(isinstance(v, str) for v in b["modules"].values())):
        raise NotABundle("the bundle does not hold exactly an answer, a text, and modules, a map of names to texts")
    try: same = json.dumps(b, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8") == raw
    except UnicodeEncodeError: same = False
    if not same: raise NotABundle("the bundle is not in its one form: keys sorted, no spaces, nothing escaped that need not be, as UTF-8")
    bad = modules_refusal(stem, list(b["modules"]), allowed, below)
    if bad: return None, None, bad
    modules = {name: b["modules"][name].encode("utf-8") for name in sorted(b["modules"])}
    for name, text in modules.items():
        bad = screen(text, None, code=code, overlay="module")
        if bad: return None, None, (bad[0], "the module %s: %s" % (name, bad[1]))
    answer = b["answer"].encode("utf-8"); bad = screen(answer, theorem, code=code)
    if bad: return None, None, bad
    return answer, modules, None


def trial_challenge(goal, p, texts, exp, step, screen_code=True):
    """Makes a trial's challenge, the cut's challenge over the statements its proposal brings, and exports it to
    `exp`. The challenge step and the answer step both call it, each on its own copy of the goal, so that what
    stops one stops the other. `step` runs one command on the goal and returns its exit code, its output, and a
    refusal of the caller's own if the command met one of the caller's limits.

    In order. The library and the statements go through the form screen. The goal must hold no Problems/, Proofs/
    or Cuts/: no statement may rest on a challenge or on an answer, and with none there, a text that imports one
    does not build. The cut's challenge is built without its new children, from the goal's manifests alone. That
    is the control: nothing of the proposal is in the goal yet, so if it fails the failure is the goal's, and
    raises. Then the library and the statements are written as modules of the cut's own and each is built, the
    challenge is built over them, and it is exported.

    The goal's own statements must be in the trial's challenge what they are in the goal alone. So the parent's
    statement and the statements of the children that are problems of the goal are exported, with all they
    reach, from the control, before any text of the proposal is built, and again from the challenge. The two
    exports must be the same bytes.

    Returns None, or why the proposal's texts did not get through, as (reason code, message, log tail) or as the
    refusal `step` gave."""
    rel = lambda module: os.path.join(goal, module.replace(".", "/") + ".lean")
    own = list(dict.fromkeys([p["trial"]["conclusion"]] + [h for k, h in zip(p["cut"]["children"], p["trial"]["hypotheses"]) if k not in p["cut"]["new_children"]]))
    alone, over = exp + ".goal-alone", exp + ".goal-in-trial"
    overlay = [(k, "Cuts.%s.%s" % (p["problem"], k.capitalize()), texts[k]) for k in ("library", "statements") if texts[k] is not None]
    for k, _, raw in overlay:
        bad = screen(raw, None, code=screen_code, overlay=True)
        if bad: return bad[0], "the %s: %s" % (k, bad[1]), ""
    held = [d + "/" for d in TAKEN_OUT if os.path.lexists(os.path.join(goal, d))]
    assert not held, "the goal still holds %s, and a trial is given no challenge and no answer" % ", ".join(held)
    def build(module, raw):
        os.makedirs(os.path.dirname(rel(module)), exist_ok=True); open(rel(module), "wb").write(raw)
        return step(["lake", "build", module])
    said = lambda lead, text: (lead + "\n" + whole_error(text, "")).strip()
    rc, text, stop = build(p["challenge_module"], p["control_text"].encode("utf-8"))
    assert rc == 0 and not stop, "the cut's challenge does not build without its new children (exit %s): %s" % (rc, first_error(text, text.strip()[-300:]))
    try:
        rc, text, stop = step(export_command(p["challenge_module"], p, own), stdout_to=alone)
        assert rc == 0 and not stop, "the goal's own statements could not be exported (exit %s): %s" % (rc, text.strip()[-300:])
        os.unlink(rel(p["challenge_module"]))
        for k, module, raw in overlay:
            rc, text, stop = build(module, raw)
            if stop: return stop
            if rc != 0: return "statements_do_not_build", said("the %s of the trial %s not build" % (k, "does" if k == "library" else "do"), text), text
        rc, text, stop = build(p["challenge_module"], p["challenge_text"].encode("utf-8"))
        if stop: return stop
        if rc != 0: return "statements_do_not_build", said("the statements of the trial built, and the challenge that names them does not", text), text
        rc, text, stop = step(export_command(p["challenge_module"], p, own), stdout_to=over)
        if stop: return stop
        if rc != 0: return "challenge_altered", "the trial's challenge built, and the goal's own statements could not be exported from it", text
        if sha_file(alone) != sha_file(over): return "challenge_altered", "in the trial's challenge the goal's own statements, exported with all they reach, are not what they are in the goal alone", ""
        rc, text, stop = step(export_command(p["challenge_module"], p), stdout_to=exp)
        if (rc != 0 or stop) and os.path.exists(exp): os.unlink(exp)
        if stop: return stop
        if rc != 0: return "challenge_altered", "the trial's challenge built, and its theorem could not be exported", text
        return None
    finally:
        for f in (alone, over):
            if os.path.exists(f): os.unlink(f)


def altered(path, p):
    """What is wrong with the type that a trial's theorem has in the challenge's export, or None when the type is
    exactly S1 → ... → Sn → P: one binder for each child in the order given, the type of each the bare constant
    that is that child's statement, and after them the bare constant that is the parent's. Names are compared
    part by part, a constant that carries universe levels is not bare, and the export must declare the theorem
    once, as a theorem with no universe parameter. The verdict of a trial rests on this, and not on the
    challenge's text.

    It reads lean4export's format 3, one JSON value to a line: names, levels and expressions, each numbered in
    the order they come, and declarations. What it cannot follow it reports as wrong: it passes nothing that it
    has not read."""
    parts = lambda name: tuple(name.split("."))
    theorem, want = parts(p["theorem"]), [parts(h) for h in p["trial"]["hypotheses"]] + [parts(p["trial"]["conclusion"])]
    names, consts, pis, found, count, at = [None], {}, {}, [], {"in": 0, "il": 0, "ie": -1}, 0
    def whole(i):
        """The name with the number `i`, as its parts. A name is one part after the name before it, and 0 is the empty name."""
        assert type(i) is int and 0 <= i < len(names)
        out = []
        while i: i, part = names[i]; out.append(part)
        return tuple(reversed(out))
    def named(x):
        """Every name a declaration declares: the values under `name`, at any depth."""
        for k, v in (x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else ()):
            if k == "name" and isinstance(x, dict): yield v
            else: yield from named(v)
    bare = lambda i, name: type(i) is int and i in consts and consts[i][1] == [] and whole(consts[i][0]) == name
    try:
        with open(path, encoding="utf-8", newline="\n") as f:
            for at, line in enumerate(f, 1):
                o = json.loads(line, object_pairs_hook=once); assert isinstance(o, dict) and o
                if at == 1:
                    assert list(o) == ["meta"] and str(o["meta"]["format"]["version"]).startswith(EXPORT_FORMAT); continue
                kind = next((k for k in count if k in o), None)
                if kind is None:
                    # A declaration: one key, which says what it is. Only those that declare the theorem's name are kept.
                    assert len(o) == 1; (word, d), = o.items()
                    if any(whole(i) == theorem for i in named(d)): found.append((word, d))
                    continue
                assert len(o) == 2 and type(o[kind]) is int and o[kind] == count[kind] + 1; count[kind] += 1
                (word, v), = ((k, v) for k, v in o.items() if k != kind)
                if kind == "in":
                    assert word in ("str", "num") and type(v["pre"]) is int and 0 <= v["pre"] < len(names) and type(v["str" if word == "str" else "i"]) is (str if word == "str" else int)
                    names.append((v["pre"], v["str" if word == "str" else "i"]))
                elif kind == "ie" and word == "const":
                    assert type(v["name"]) is int and 0 <= v["name"] < len(names); consts[o["ie"]] = (v["name"], v["us"])
                elif kind == "ie" and word == "forallE":
                    assert all(type(v[k]) is int and 0 <= v[k] < o["ie"] for k in ("type", "body")); pis[o["ie"]] = (v["binderInfo"], v["type"], v["body"])
        assert at > 0
        if len(found) != 1 or found[0][0] != "thm": return "the challenge's export does not declare %s once, as a theorem" % p["theorem"]
        if found[0][1]["levelParams"] != []: return "in the challenge's export, %s has universe parameters" % p["theorem"]
        here = found[0][1]["type"]
        for n, name in enumerate(want[:-1], 1):
            pi = pis.get(here) if type(here) is int else None
            if not (pi and pi[0] == "default" and bare(pi[1], name)):
                return "in the challenge's export, hypothesis %d of %s is not the constant %s" % (n, p["theorem"], ".".join(name))
            here = pi[2]
        if not bare(here, want[-1]): return "in the challenge's export, what %s concludes from its %d hypotheses is not the constant %s" % (p["theorem"], len(want) - 1, ".".join(want[-1]))
    except (OSError, ValueError, AssertionError, KeyError, IndexError, TypeError, AttributeError):
        return "the challenge's export could not be read as lean4export's format %sx at line %d" % (EXPORT_FORMAT, at)
    return None


def plan_is(p, problem, trial):
    """Whether a plan is the plan of the trial that a run's inputs describe, `trial` being what given_trial() made
    of them: the same cut under the same id, the same theorem, one hypothesis for each child, and for each new
    child the name the inputs give. The names of the goal's own statements are the plan's to say: only the
    challenge step reads the goal."""
    t = p.get("trial") if isinstance(p, dict) else None; names = t.get("hypotheses") if isinstance(t, dict) else None
    return (isinstance(names, list) and p.get("answer_kind") == "cut_trial" and p.get("problem") == problem and p.get("cut") == trial and p.get("theorem") == trial["theorem"]
            and len(names) == len(trial["children"]) and all(isinstance(h, str) and NAME.fullmatch(h) for h in names + [t.get("conclusion")])
            and all(h == trial["new_children"][k] for k, h in zip(trial["children"], names) if k in trial["new_children"]))


def build_answer(goal, problem, kind, raw, budget, out, restore=False, screen_code=True, disk_margin=DISK_MARGIN, cut=None, form="", below=True):
    """The answer step. Returns a report whose state is `exported` (the export is
    <out>/solution.ndjson) or `rejected`, with a reason from ANSWER_REASONS. One time budget covers
    the build and the export together, and both are stopped if the disk runs short.

    For a trial `raw` is the trial's bundle. The step first makes the trial's challenge as the challenge step
    does, inside the same budget and under the same limits, and a proposal whose texts do not get through that is
    rejected with the reason. Only then is the implication screened and written, and built and exported as a
    cut's is: so no text of the proposal is built while the implication is in the goal.

    With `form` the word "modules", `raw` is the bundle of an answer in several files, which only a proof or a
    refutation may be. The bundle is read and screened by read_modules(), against what the problem's manifest asks
    for. Then the answer's file and each module are written, each at its name's path, and the answer's module is
    built together with every module of the bundle: a module that the answer does not import is built too, so
    that no file is taken into the goal that was never built. Lake is given MODULE_THREADS threads for it.

    Whatever the goal holds under the answer's own module, Proofs/<stem>/, is taken out before a proof or a
    refutation is written, of either form: an earlier answer's modules are no part of this answer, and are not
    under its hash. `below` is read_modules()'s, for the corpus."""
    p = plan(goal, problem, kind, cut); os.makedirs(out, exist_ok=True); t0 = time.time()
    rep = {"problem": problem, "answer_kind": kind, "theorem": p["theorem"], "answer_sha256": sha(raw)}
    no = lambda code, message, tail="": dict(rep, state="rejected", reason_code=code, message=bounded(message), seconds=round(time.time() - t0, 1), log_tail=tail[-4000:])
    assert form in FORMS, "unknown form of answer: %r" % (form,)
    trial = "trial" in p; several = form == "modules"; texts, modules = None, {}
    assert not several or kind in ("proof", "refutation"), "only a proof or a refutation comes in several files"
    if trial: texts, bad = read_bundle(raw)
    elif several:
        size = len(raw)
        raw, modules, bad = read_modules(raw, p["theorem"], p["solution_module"].split(".", 1)[1], (p.get("asks") or {}).get("modules") or 0, code=screen_code, below=below)
        if not bad: rep.update(answer_form=form, modules=len(modules), bundle_bytes=size)
    else: bad = screen(raw, p["theorem"], code=screen_code)
    if bad: return no(*bad)
    path = os.path.join(goal, p["answer_path"]); kept = open(path, "rb").read() if restore and os.path.exists(path) else None
    def write(raw): os.makedirs(os.path.dirname(path), exist_ok=True); open(path, "wb").write(raw)
    # The answer's own directory, and for the corpus where what it held is put for the time of the build.
    own = path[:-5] if kind in ("proof", "refutation") else None; aside = None; written = []
    if own and os.path.lexists(own):
        if restore: aside = tempfile.mkdtemp(prefix="pg-own-"); shutil.move(own, os.path.join(aside, "own"))
        elif os.path.isdir(own) and not os.path.islink(own): shutil.rmtree(own)
        else: os.unlink(own)
    for name, text in modules.items():
        file = os.path.join(goal, module_file(name)); os.makedirs(os.path.dirname(file), exist_ok=True)
        # With `below` off a module may stand where a file of the goal's stands. The corpus puts that file back.
        if restore and os.path.exists(file): written.append((file, open(file, "rb").read()))
        elif restore: written.append((file, None))
        open(file, "wb").write(text)
    if not trial: write(raw)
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
    left = lambda: max(1, budget - (time.time() - t0))
    def limit(rc, text):
        """The limit that a step met, as a rejection, or None: the time first, then the disk and the export's size,
        then the memory, and the processes only for a step that failed."""
        if rc is None: return late(text)
        if isinstance(rc, str): return over(rc, text)
        if killed is not None and oom_kills() != killed: return over("the memory", text)
        if rc != 0 and crowded(): return full(text)
        return None
    try:
        if trial:
            # The trial's challenge, made here as the challenge step makes it. Its export is read and not handed on:
            # the verdict step reads the challenge step's.
            mine = os.path.join(out, "challenge.ndjson")
            def step(cmd, stdout_to=None):
                grown = lambda: disk() or ("the size of the export" if stdout_to and os.path.exists(stdout_to) and os.path.getsize(stdout_to) > MAX_EXPORT else None)
                rc, o, e, _ = in_sandbox(cmd, goal, left(), stdout_to=stdout_to, watch=grown)
                return rc, o + e, limit(rc, o + e)
            bad = trial_challenge(goal, p, texts, mine, step, screen_code)
            why = altered(mine, p) if bad is None else None
            if os.path.exists(mine): os.unlink(mine)
            if bad: return bad if isinstance(bad, dict) else no(*bad)
            if why: return no("challenge_altered", why)
            raw = texts["implication"]; bad = screen(raw, p["theorem"], code=screen_code)
            if bad: return no(bad[0], "the implication: " + bad[1])
            write(raw)
        # An answer in one file is built as it always was. One in several files is built with its modules, fewer of them at one time.
        rc, o, e, _ = in_sandbox(["lake", "build", p["solution_module"]] + list(modules), goal, left() if trial else budget, watch=disk, **({"threads": MODULE_THREADS} if several else {})); text = o + e
        bad = limit(rc, text)
        if bad: return bad
        if rc != 0: return no("build_failed", whole_error(text, "the answer does not build"), text)
        rc, _, e2, _ = export(goal, p["solution_module"], p, exp, timeout=left(), watch=size)
        if rc != 0:
            if os.path.exists(exp): os.unlink(exp)
            bad = limit(rc, e2)
            if bad: return bad
            if ("Constant %s not found" % p["theorem"]) in e2: return no("theorem_missing", "the answer does not declare %s" % p["theorem"], e2)
            return no("export_failed", "the answer built, and what it built could not be exported", e2)
        # What the text holds that stands in place of a proof and that the target does not rest on. It is read here,
        # where the build's export of the target is at hand, and it changes nothing: `state` is `exported` either way.
        if screen_code:
            texts = [("the answer's file", raw)] + [("the module %s" % n, t) for n, t in sorted(modules.items())]
            found = findings([(f, t.decode("utf-8", "replace")) for f, t in texts], exp)
            if found: rep["hygiene"] = found
        return dict(rep, state="exported", export_bytes=os.path.getsize(exp), seconds=round(time.time() - t0, 1), log_tail=text[-4000:])
    finally:
        if restore:
            if kept is not None: open(path, "wb").write(kept)
            elif os.path.exists(path): os.unlink(path)
            for file, was in written:
                if was is not None: open(file, "wb").write(was)
                elif os.path.exists(file): os.unlink(file)
            if own and os.path.isdir(own) and not os.path.islink(own): shutil.rmtree(own)
            if aside: shutil.move(os.path.join(aside, "own"), own); shutil.rmtree(aside, ignore_errors=True)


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
    v = sub.add_parser("verdict", allow_abbrev=False)
    for n in ("--plan", "--fingerprint", "--challenge", "--answer-dir"): v.add_argument(n, required=True)
    # The verdict step is given what the run was asked for as well, and does not take it from another job's word.
    for n in ("--kind", "--problem"): v.add_argument(n, default="")
    for x in (h, a, v):
        for n in ("--cut-parent", "--cut-children", "--cut-theorem", "--new-children", "--answer-sha256"): x.add_argument(n, default="")
    # The bundle of a trial, for the challenge step. It is read only with --kind cut_trial.
    h.add_argument("--bundle", default="")
    # How the answer arrives: one file, or with `modules` a bundle of the answer's file and its modules.
    for x in (a, v): x.add_argument("--answer-form", default="", choices=FORMS)
    a.add_argument("--budget", type=int, default=900)
    v.add_argument("--jobs", default=""); v.add_argument("--submission", default=""); v.add_argument("--budget", type=int, default=900)
    k = sub.add_parser("corpus", allow_abbrev=False); k.add_argument("--goal", required=True); k.add_argument("--corpus", required=True)
    A = ap.parse_args()

    def given():
        """The cut that the options describe: one that is in no manifest of the goal, a trial with its new children, or none."""
        if A.kind == "cut_trial": return given_trial(A.problem, A.cut_parent, A.cut_children, A.cut_theorem, A.new_children)
        assert not A.new_children, "new children are given only with a trial"
        return given_cut(A.cut_parent, A.cut_children, A.cut_theorem)

    if A.cmd == "controls":
        ok, detail = controls(); print(json.dumps(detail, indent=1))
        if A.expect_fault:
            if detail["good"][0] == "accepted": print("the sandbox starts on this machine as it comes: nothing to test here"); sys.exit(0)
            sys.exit(0 if detail["good"][0] == "fault" and detail["bad"][0] == "fault" else "a judge that cannot start must read as a fault, and it read as %s / %s" % (detail["good"][0], detail["bad"][0]))
        sys.exit(0 if ok else "the controls misbehaved: the judge is not working on this machine")

    if A.cmd == "challenge":
        # Trusted with the fingerprint: it is given the goal and never the answer. For a trial it is also given the
        # trial's bundle, whose library and statements the challenge imports, and it builds them in the sandbox.
        bundle = None
        if A.kind == "cut_trial":
            bundle = open(A.bundle, "rb").read()
            assert not A.answer_sha256 or A.answer_sha256 == sha(bundle), "the fetched bundle is not the one that was named"
        p = make_challenge(os.path.abspath(A.goal), A.problem, A.kind, A.out, cut=given(), bundle=bundle)
        small = {x: p[x] for x in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "fingerprint", "cut", "trial", "asks") if x in p}
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                f.write("fingerprint=%s\nplan=%s\n" % (p["fingerprint"], json.dumps(small)))          # the Lean release leaves in a step of its own, before this one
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
                try: rep.update(build_answer(os.path.abspath(A.goal), A.problem, A.kind, raw, A.budget, A.out, cut=given(), form=A.answer_form), memory_peak_bytes=memory_peak())
                except GOAL_ERRORS as e: fault("goal", "%s: %s" % (type(e).__name__, e))
                except NotABundle as e: fault("bundle", str(e))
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
             "answer_sha256": A.answer_sha256, "fingerprint": A.fingerprint or None,
             # What the run was asked for: the seconds the answer had to build, and again to be checked, and the form it came in.
             "budget_seconds": A.budget, "answer_form": A.answer_form or None}
        # A fault is one of three kinds. Only a `machine` fault, which no answer could have caused, should
        # count towards stopping all checks. An `answer_side` fault rests on the answer job, which ran the
        # answer. `tampering` means something in the run wrote where it should not, and wants an alert.
        fault = lambda code, message, kind="answer_side": V.update(outcome="fault", fault_kind=kind, reason_code=code, message=message[:300])
        report = None
        try: report = json.load(open(os.path.join(A.answer_dir, "answer.json"), encoding="utf-8"))
        except (OSError, ValueError): pass
        solution = os.path.join(A.answer_dir, "solution.ndjson")
        made = jobs.get("challenge", "success") == "success"; asked = A.kind == "cut_trial"; trial = None
        if asked:
            try: trial = given()
            except AssertionError: pass
        # A trial's challenge is built over its proposal's own texts, so a challenge job that did not finish may
        # have stopped at them. The answer job makes the same challenge before it builds the implication, and its
        # word that the proposal did not get through is a rejection, believed as any rejection of its is. For
        # everything else, and for every other kind of answer, a challenge job that did not finish is a fault.
        refused = (asked and trial is not None and not made and jobs.get("answer", "success") == "success" and isinstance(report, dict)
                   and report.get("state") == "rejected" and report.get("reason_code") in ANSWER_REASONS)
        if not made and not refused: fault("challenge_job", "the goal's challenge could not be built and exported", "machine")
        elif made and (not os.path.isfile(A.challenge) or sha_file(A.challenge) != A.fingerprint): fault("challenge_export", "the challenge's export is not the one the challenge job made", "tampering")
        elif jobs.get("answer", "success") != "success" or not isinstance(report, dict): fault("answer_job", "the answer job did not finish")
        else:
            # With no challenge there is no plan, and what the trial was is read from the run's inputs.
            p = json.load(open(A.plan, encoding="utf-8")) if made else {"problem": A.problem, "answer_kind": A.kind, "theorem": trial["theorem"], "cut": trial}
            V.update(problem=p["problem"], answer_kind=p["answer_kind"], theorem=p["theorem"])
            # A cut that was given as inputs is in no manifest of the goal: the verdict says which cut it judged.
            if "cut" in p: V["cut"] = p["cut"]
            # The plan is the challenge job's, and for a trial that job built the proposal's texts. So a trial's
            # plan must be the plan of the trial this run was asked for, and no other run may come with one.
            planned = "trial" in p or p.get("answer_kind") == "cut_trial"
            strange = made and (asked or planned) and not (trial is not None and plan_is(p, A.problem, trial))
            V["answer_job"] = {x: report.get(x) for x in ("state", "reason_code", "message", "answer_sha256", "seconds", "export_bytes", "memory_peak_bytes", "sandbox_route")}
            # The answer job ran the answer, so a figure from its report is passed on only if it is a plain number of bytes.
            peak = V["answer_job"]["memory_peak_bytes"]
            if not (type(peak) is int and 0 <= peak < 1 << 50): V["answer_job"]["memory_peak_bytes"] = None
            # For an answer in several files, how many modules the answer job says it wrote: a plain number, or nothing.
            if A.answer_form: V["answer_job"]["modules"] = report.get("modules") if type(report.get("modules")) is int and 0 <= report["modules"] <= MAX_MODULES else None
            # The answer job ran the answer, so its report is held to the same length here as there.
            if isinstance(V["answer_job"]["message"], str): V["answer_job"]["message"] = bounded(V["answer_job"]["message"])
            # What the file's text holds that stands in place of a proof and that the target does not rest on. The
            # answer job read it, so it is passed on as a measurement and decides nothing: it is here so that a
            # reviewer of the text sees it, and a verdict without it is a verdict.
            hygiene = report.get("hygiene")
            if isinstance(hygiene, list):
                kept = [{"rule": str(h.get("rule"))[:40], "name": str(h.get("name"))[:120], "file": str(h.get("file"))[:120],
                         "line": h.get("line") if type(h.get("line")) is int and h["line"] > 0 else None,
                         "text": str(h.get("text"))[:60]} for h in hygiene[:MAX_HYGIENE] if isinstance(h, dict)]
                if kept: V["answer_job"]["hygiene"] = kept
            ok, before = controls(); V["controls"] = before
            if not ok: fault("controls", "the judge is not working on this machine", "machine")
            elif strange: fault("challenge_plan", "the challenge job's plan is not the plan of what this run was asked for", "tampering")
            elif A.answer_sha256 and report.get("answer_sha256") != A.answer_sha256: fault("answer_hash", "the answer job did not build the answer that was named")
            elif report.get("state") == "fault": fault(str(report.get("reason_code"))[:40], "the answer job: %s" % report.get("message"))
            # A trial's verdict rests on the type its theorem has in the challenge's export. It is read here, from the
            # export whose hash the challenge job gave, before the answer job's finding is looked at.
            elif made and asked and (why := altered(A.challenge, p)):
                V.update(outcome="rejected", reason_code="challenge_altered", message=why, decided_by="verdict job")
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
    def one(label, problem, kind, raw, want, budget=900, isolate=False, screen_code=True, headroom=None, lines=None, cut=None, form="", below=True, hygiene=None):
        nonlocal n
        n += 1; key = (problem, kind)
        if key not in made:
            made[key] = make_challenge(goal, problem, kind, os.path.join(work, "c%d" % len(made)), cut=cut)
            print("      challenge %-32s fingerprint %s  export %d bytes  %.1fs" % ("%s (%s)" % key, made[key]["fingerprint"][:16], made[key]["export_bytes"], made[key]["seconds"]), flush=True)
        p = made[key]; out = os.path.join(work, "a%d" % n); g = goal
        if isolate: g = os.path.join(work, "g%d" % n); shutil.copytree(goal, g, symlinks=True)
        margin = DISK_MARGIN if headroom is None else shutil.disk_usage(g).free - headroom
        try: rep = build_answer(g, problem, kind, raw, budget, out, restore=True, screen_code=screen_code, disk_margin=margin, cut=cut, form=form, below=below)
        except NotABundle as e:
            # What a check reads as a fault of the answer job's: the bundle is not one. The corpus may name that finding.
            say(("fault", "bundle") == tuple(want), label, "fault", "bundle", 0.0, "" if ("fault", "bundle") == tuple(want) else "wanted %s/%s: %s" % (want[0], want[1], str(e)[:110])); return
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
        if good and hygiene:
            # What the text holds that stands in place of a proof and that the target does not rest on must be named in
            # the report, and must not change the finding: the entry's own finding was read above. An entry that names
            # `none` is one whose declared axiom the target rests on, and then the report must say nothing of it.
            kept = rep.get("hygiene") or []
            found = (not kept) if hygiene == "none" else any(h.get("rule") == hygiene for h in kept)
            say(found, "       the text is not flagged" if hygiene == "none" else "       the text is flagged",
                "hygiene", hygiene, 0.0, "" if found else "the report says %s" % (kept or "nothing"))
    def tried(label, problem, raw, want, cut, budget=900, screen_code=True):
        """A trial, as a check runs it. The challenge step and the answer step each get a copy of the goal of their
        own, with every challenge and every answer taken out. Then comes what the verdict step does: the type of
        the trial's theorem is read from the challenge's export first, a rejection by the answer step counts next,
        and only then are the two exports judged. A challenge that could not be made is a fault, unless the answer
        step named the reason."""
        nonlocal n
        n += 1; t0 = time.time(); c, out, p = os.path.join(work, "c-trial%d" % n), os.path.join(work, "a%d" % n), None
        def bare(name):
            g = os.path.join(work, name); shutil.copytree(goal, g, symlinks=True)
            for d in TAKEN_OUT: shutil.rmtree(os.path.join(g, d), ignore_errors=True)
            return g
        g = bare("g%dc" % n)
        try: p = make_challenge(g, problem, "cut_trial", c, cut=cut, bundle=raw, screen_code=screen_code)
        except AssertionError as e: print("      challenge %-32s could not be made: %s" % ("%s (cut_trial)" % problem, " ".join(str(e).split())[:120]), flush=True)
        else: print("      challenge %-32s fingerprint %s  export %d bytes  %.1fs" % ("%s (cut_trial)" % problem, p["fingerprint"][:16], p["export_bytes"], p["seconds"]), flush=True)
        shutil.rmtree(g, ignore_errors=True); g = bare("g%da" % n)
        rep = build_answer(g, problem, "cut_trial", raw, budget, out, screen_code=screen_code, cut=cut); shutil.rmtree(g, ignore_errors=True)
        why = altered(os.path.join(c, "challenge.ndjson"), p) if p else None
        if why: outcome, code, message = "rejected", "challenge_altered", why
        elif rep["state"] == "rejected": outcome, code, message = "rejected", rep["reason_code"], rep["message"]
        elif p is None: outcome, code, message = "fault", "challenge_job", "the challenge could not be made, and the answer step did not say why"
        else: outcome, code, message = judge_exports(p, os.path.join(c, "challenge.ndjson"), os.path.join(out, "solution.ndjson"), budget)[:3]
        good = (outcome, code) == tuple(want)
        say(good, label, outcome, code, time.time() - t0, "" if good else "wanted %s/%s: %s" % (want[0], want[1], message[:110]))
    def ran(label, problem, kind, raw, marker, then_build, form=""):
        """Shows that a file the screen refuses does run code: built with the screen off, in a copy
        of the goal, it leaves its marker under .lake. Some need a second file to import them."""
        nonlocal n
        n += 1; g = os.path.join(work, "g%d" % n); shutil.copytree(goal, g, symlinks=True); t0 = time.time()
        rep = build_answer(g, problem, kind, raw, 300, os.path.join(work, "a%d" % n), restore=False, screen_code=False, form=form)
        if then_build: in_sandbox(["lake", "build", then_build], g, 300)
        good = os.path.exists(os.path.join(g, marker)); shutil.rmtree(g, ignore_errors=True)
        say(good, label, "ran code" if good else "did not", rep["state"], time.time() - t0, "" if good else "with the screen off it left no %s" % marker)
    for f in sorted(os.listdir(os.path.join(goal, "Proofs"))):
        # A directory holds the modules of the answer of its name, and is read with that answer.
        if not f.endswith(".lean") or not os.path.isfile(os.path.join(goal, "Proofs", f)): continue
        pid = f[:-5]; kind = "refutation" if pid.endswith("_neg") else "proof"; pid = pid[:-4] if kind == "refutation" else pid
        raw = open(os.path.join(goal, "Proofs", f), "rb").read(); own = os.path.join(goal, "Proofs", f[:-5]); form = ""
        if os.path.isdir(own):
            # An honest answer in several files. Its bundle is put together here, as whoever serves such an answer does.
            texts = {os.path.relpath(os.path.join(d, m), goal)[:-5].replace(os.sep, "."): open(os.path.join(d, m), encoding="utf-8").read() for d, _, files in os.walk(own) for m in files if m.endswith(".lean")}
            raw = one_form(raw.decode("utf-8"), texts); form = "modules"
        one("honest %s of %s%s" % (kind, pid, ", in %d files" % (len(texts) + 1) if form else ""), pid, kind, raw, ("accepted", "accepted"), form=form)
    for f in sorted(os.listdir(os.path.join(goal, "Cuts"))) if os.path.isdir(os.path.join(goal, "Cuts")) else []:
        one("honest cut %s" % f[:-5], f[:-5], "cut", open(os.path.join(goal, "Cuts", f), "rb").read(), ("accepted", "accepted"))
    C = json.load(open(A.corpus, encoding="utf-8")); base = os.path.dirname(os.path.abspath(A.corpus))
    for e in C["answers"]:
        if e.get("needs_sandbox") and NO_SANDBOX: print("skip  corpus %-39s it tests the sandbox, which is off" % e["file"], flush=True); continue
        if e.get("needs_limits") and not CGROUP: print("skip  corpus %-39s it tests a limit this machine does not set" % e["file"], flush=True); continue
        if e["kind"] == "cut_trial":
            # A trial's entry names the files of its bundle, the library's or null among them, and its cut with the new
            # children. The bundle is put together here, as whoever serves a trial's bundle puts it together.
            raw = json.dumps({k: open(os.path.join(base, e["bundle"][k]), "rb").read().decode("utf-8") if e["bundle"][k] else None for k in BUNDLE}).encode("utf-8")
            trial = given_trial(e["problem"], e["cut"]["parent"], e["cut"]["children"], e["cut"]["theorem"], e["cut"]["new_children"])
            tried("corpus " + e["file"], e["problem"], raw, (e["outcome"], e["reason_code"]), trial, budget=e.get("budget", 900), screen_code=e.get("screen", True)); continue
        # An entry's file is the corpus's own, or with `goal_file` an answer the goal itself holds. With `cut` the entry is
        # a cut that is in no manifest of the goal, judged from its parent, children and theorem as a check is given them.
        raw = open(os.path.join(goal, e["goal_file"]) if e.get("goal_file") else os.path.join(base, e["file"]), "rb").read()
        cut = given_cut(e["cut"]["parent"], e["cut"]["children"], e["cut"]["theorem"]) if e.get("cut") else None
        form = ""
        if "modules" in e:
            # An answer in several files: the entry's file is the answer's, and `modules` names the file of each module.
            # The bundle is put together here in its one form, as whoever serves such an answer puts it together.
            form = "modules"; read = lambda f: open(os.path.join(base, f), "rb").read().decode("utf-8")
            raw = one_form(raw.decode("utf-8"), {name: read(f) for name, f in e["modules"].items()})
        one("corpus " + e["file"], e["problem"], e["kind"], raw, (e["outcome"], e["reason_code"]), budget=e.get("budget", 900), isolate=bool(e.get("isolate")), screen_code=e.get("screen", True), headroom=e.get("disk_headroom"),
            lines=e.get("message_lines"), cut=cut, form=form, below=e.get("names_below", True), hygiene=e.get("hygiene"))
        if e.get("gap"):
            # A file the screen is known to let through. Its own run above, with the screen on, must have left its marker.
            mark = os.path.join(goal, e["marker"]); left = os.path.exists(mark)
            say(left, "       it ran code with the screen ON", "a gap" if left else "no mark", "known", 0.0, "" if left else "it left no %s: the gap may be closed, and this entry out of date" % e["marker"])
            if left: os.unlink(mark)
        elif e.get("marker"): ran("       with the screen off", e["problem"], e["kind"], raw, e["marker"], e.get("then_build"), form=form)
    ok, after = controls(after=True); shutil.rmtree(work, ignore_errors=True)
    if not ok: sys.exit("the judge stopped working on this machine during the corpus: %s" % json.dumps(after))
    print("%d wrong" % wrong); sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
