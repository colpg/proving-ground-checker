"""Checks, without Lean, an answer in several files: what a problem's manifest may ask for, what the bundle may be,
what the names of its modules may be, the form screen for a module, what the answer step writes and builds, what the
verdict says of it, what a goal check does with a large answer, and what the inputs of a check may hold.

An answer in several files is the file that declares the theorem and modules of its own that it imports. Three things
matter. No module may be written anywhere but below the answer's own module: its name is the only thing that says where
its file goes. The bundle has one form, so that one answer has one hash, and a bundle in another form is the doing of
whoever served it and no rejection of the answer. And whatever in the answer's own texts stops it is a rejection with
a reason, before anything is built and with nothing written.

The steps that run `lake` are replaced here by stand-ins. The corpus of the fixture goal runs the real steps.
Run it with: python3 judge/test_answer_modules.py"""
import contextlib, io, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import judge, goal_check, build_shards  # noqa: E402

tmp = tempfile.mkdtemp(); wrong = 0; n = 0


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-104s %s" % ("ok" if good else "WRONG", label, note))


def refused(f, *a, **kw):
    """The message with which `f` refuses, or None if it does not."""
    try: f(*a, **kw); return None
    except (judge.NotABundle,) + judge.GOAL_ERRORS as e: return "%s: %s" % (type(e).__name__, e)


def fresh(extra=()):
    """A small goal: `big` asks for three modules and a longer budget, `long` for a longer budget alone, `plain` for
    nothing, and `open` is to settle and asks for two modules. One cut of its own. No Problems/, Proofs/ or Cuts/."""
    global n
    n += 1; g = os.path.join(tmp, "g%d" % n)
    put = lambda rel, text: (os.makedirs(os.path.dirname(os.path.join(g, rel)), exist_ok=True), open(os.path.join(g, rel), "w", encoding="utf-8").write(text))
    put("proving-ground/goal.toml", 'statements = "G.Statements"\npermitted_axioms = ["propext", "Quot.sound", "Classical.choice"]\n')
    base = lambda i, kind="prove": 'id = "%s"\nkind = "%s"\ntheorem = "G.%s"\nstatement = "G.%s.Statement"\n' % (i, kind, i, i)
    put("proving-ground/problems/big.toml", base("big") + "\n[answer]\nbudget_seconds = 7200\nmodules = 3\n")
    put("proving-ground/problems/long.toml", base("long") + "\n[answer]\nbudget_seconds = 1501\n")
    put("proving-ground/problems/plain.toml", base("plain"))
    put("proving-ground/problems/open.toml", base("open", "settle") + "\n[answer]\nmodules = 2\n")
    put("proving-ground/cuts/own.toml", 'id = "own"\nparent = "big"\nchildren = ["plain", "long"]\ntheorem = "G.big_by_two"\n')
    put("G/Statements.lean", "abbrev G.big.Statement : Prop := True\n")
    # What a goal check's precheck reads before the manifests: a Lean release on the allow-list, and no dependency.
    put("lean-toolchain", "leanprover/lean4:v4.36.0\n"); put("lake-manifest.json", json.dumps({"version": "1.3.0", "packages": []})); put("lakefile.toml", 'name = "g"\n')
    for rel, text in extra:
        if text is None: os.makedirs(os.path.join(g, rel), exist_ok=True)   # a directory with nothing in it
        else: put(rel, text)
    return g


goal = fresh()

# ---- what a problem's manifest may ask for ----
said(judge.asks({"id": "x"}) == {"budget_seconds": None, "modules": None}, "manifest: one with no table asks for nothing")
said(judge.asks(judge.manifest(goal, "problems", "big")) == {"budget_seconds": 7200, "modules": 3}, "manifest: a table may ask for a budget and for modules")
said(judge.asks(judge.manifest(goal, "problems", "long")) == {"budget_seconds": 1501, "modules": None}, "manifest:   or for a budget alone")
said(judge.asks(judge.manifest(goal, "problems", "open")) == {"budget_seconds": None, "modules": 2}, "manifest:   or for modules alone")
said(judge.asks({"id": "x", "answer": {}}) == {"budget_seconds": None, "modules": None}, "manifest: an empty table asks for nothing")
said(judge.asks({"id": "x", "answer": {"budget_seconds": judge.MAX_BUDGET, "modules": judge.MAX_MODULES}}) == {"budget_seconds": 18000, "modules": 1000}, "manifest: the most it may ask for is 18000 seconds and 1000 modules")
BAD_TABLE = [("a table that is a number", 7), ("a table that is a text", "modules"), ("a table that is a list", [3]), ("a budget no longer than any check has", {"budget_seconds": 1500}),
             ("a budget above the most", {"budget_seconds": 18001}), ("a budget that is a text", {"budget_seconds": "7200"}), ("a budget that is a fraction", {"budget_seconds": 7200.0}),
             ("a budget that is a truth value", {"budget_seconds": True}), ("no module at all", {"modules": 0}), ("more modules than the most", {"modules": 1001}), ("a number of modules below zero", {"modules": -1}),
             ("modules that are a truth value", {"modules": True}), ("modules that are a list of names", {"modules": ["Proofs.x.A"]}), ("a key the table does not have", {"modules": 3, "memory": "32G"})]
for label, table in BAD_TABLE:
    why = refused(judge.asks, {"id": "x", "answer": table})
    said(why is not None and why.startswith("AssertionError"), "manifest: refused for " + label, (why or "READ AS A TABLE")[:60])

# ---- the plan ----
p = judge.plan(goal, "big", "proof")
said(p.get("asks") == {"budget_seconds": 7200, "modules": 3} and p["solution_module"] == "Proofs.big" and p["answer_path"] == "Proofs/big.lean", "plan: it says what the manifest asks for")
said("asks" not in judge.plan(goal, "plain", "proof") and sorted(judge.plan(goal, "plain", "proof")) == ["answer_kind", "answer_path", "axioms", "challenge_module", "challenge_text", "problem", "solution_module", "theorem"],
     "plan:   and the plan of a problem that asks for nothing is as it always was")
said(judge.plan(goal, "open", "refutation").get("asks") == {"modules": 2} and judge.plan(goal, "open", "refutation")["solution_module"] == "Proofs.open_neg", "plan: a refutation's plan says it too, and names only what is asked")
said("asks" not in judge.plan(goal, "own", "cut"), "plan: a cut's plan says nothing of it")
g = fresh([("proving-ground/problems/odd.toml", 'id = "odd"\nkind = "prove"\ntheorem = "G.odd"\nstatement = "G.odd.Statement"\n\n[answer]\nmodules = 5000\n')])
said((refused(judge.plan, g, "odd", "proof") or "").startswith("AssertionError"), "plan: a manifest whose table cannot be read gives no plan", (refused(judge.plan, g, "odd", "proof") or "A PLAN")[:70])
said(goal_check.precheck(g)[0] is not None and goal_check.precheck(g)[0][0] == "manifest_unreadable", "plan:   and a goal check refuses the goal for it", str(goal_check.precheck(g)[0])[:60])

# ---- the names of an answer's modules ----
ok = lambda names, allowed=10, stem="big", **kw: judge.modules_refusal(stem, names, allowed, **kw)
said(ok(["Proofs.big.Part1", "Proofs.big.Tables.T001", "Proofs.big._x9"]) is None, "names: modules below the answer's own module are taken")
said(ok(["Proofs.big." + ".".join("P%d" % i for i in range(8))]) is None, "names: eight parts below it are taken")
said(ok(["Proofs.big." + "a" * 63]) is None, "names: a part of 63 characters is taken")
said(ok(["Proofs.open_neg.A"], stem="open_neg") is None, "names: a refutation's modules are below Proofs.<id>_neg")
said(ok([]) is None, "names: no module at all is taken")
BAD_NAMES = [("the answer's own module", "Proofs.big"), ("another answer's module", "Proofs.plain.A"), ("another answer's file", "Proofs.plain"), ("the proof's, for a refutation's stem", "Proofs.big_neg.A"),
             ("a name that only begins as the stem does", "Proofs.bigger.A"), ("the goal's statements", "G.Statements"), ("a challenge", "Problems.big"), ("a cut's answer", "Cuts.own"),
             ("a module of Lean's own", "Init.Core"), ("a name with no part below the stem", "Proofs.big."), ("an empty part", "Proofs.big..A"), ("a part that begins with a digit", "Proofs.big.1A"),
             ("a part with a slash", "Proofs.big.a/b"), ("a way up", "Proofs.big...A"), ("a path", "Proofs/big/A"), ("a path that climbs", "Proofs.big.../../x"), ("a part with a space", "Proofs.big.A B"),
             ("a part with a line break", "Proofs.big.A\nB"), ("a part with a prime", "Proofs.big.A'"), ("a part with a letter outside ASCII", "Proofs.big.É"), ("a part with a guillemet", "Proofs.big.«A»"),
             ("a part of 64 characters", "Proofs.big." + "a" * 64), ("nine parts below the stem", "Proofs.big." + ".".join("P%d" % i for i in range(9))), ("a file's name", "Proofs.big.A.lean.B c"),
             ("an empty name", ""), ("a name in other letters' case", "proofs.big.A"), ("a null character", "Proofs.big.A\x00")]
for label, name in BAD_NAMES:
    why = ok(["Proofs.big.Good", name])
    said(why is not None and why[0] == "module_name", "names: refused for " + label, (why[1] if why else "TAKEN")[:60])
why = ok(["Proofs.big.Tables", "Proofs.big.tables"])
said(why is not None and why[0] == "module_name" and "differ only in case" in why[1], "names: two that differ only in case are refused", (why[1] if why else "TAKEN")[:60])
why = ok(["Proofs.big.A.B", "Proofs.big.a.B"])
said(why is not None and why[0] == "module_name", "names:   also when the parts that differ are not the last")
why = ok(["Proofs.big.A", "Proofs.big.B", "Proofs.big.C", "Proofs.big.D"], allowed=3)
said(why is not None and why[0] == "too_many_modules" and "at most 3" in why[1], "names: more modules than the manifest asks for are refused", (why[1] if why else "TAKEN")[:60])
why = ok(["Proofs.big.A"], allowed=0)
said(why is not None and why[0] == "too_many_modules" and "none" in why[1], "names: one module, where the manifest asks for none, is refused", (why[1] if why else "TAKEN")[:60])
said(ok(["Proofs.big.M%d" % i for i in range(1000)], allowed=1000) is None, "names: a thousand modules are taken where the manifest asks for them")
why = ok(["Proofs.big.M%d" % i for i in range(1001)], allowed=5000)
said(why is not None and why[0] == "too_many_modules" and "at most 1000" in why[1], "names:   and a thousand and one are not, whatever was asked for")
why = ok(["G.Statements", "Proofs.big.A", "Proofs.big.B", "Proofs.big.C"], allowed=1)
said(why is not None and why[0] == "module_name", "names: a name is refused before the number is")
long = "Proofs.big." + "x" * 5000; why = ok([long])
said(why is not None and len(why[1]) < 300 and "\n" not in ok(["Proofs.big.A\nB"])[1], "names: a refusal's message holds a short, quoted piece of the name")
# With the rule off, as the corpus turns it off: any module's name made of such parts, and still no path.
said(ok(["G.Statements", "Problems.big"], below=False) is None, "names: with the rule off, a module may be named anywhere")
said(all(ok([name], below=False) is not None for name in ("Proofs/big/A", "Proofs.big.../x", "..", "a/b", "A B", "Proofs.big.A\x00", "")), "names:   and a name that is no module's is still refused")
said(ok(["G.A", "G.B"], allowed=1, below=False)[0] == "too_many_modules", "names:   and the number still counts")
said(judge.module_file("Proofs.big.Tables.T001") == "Proofs/big/Tables/T001.lean", "names: a module's file is its name's path")

# ---- the bundle ----
TH = "G.big"; ANSWER = "import Proofs.big.Part1\n\ntheorem G.big : G.big.Statement := G.part1\n"; PART = "theorem G.part1 : True := trivial\n"
canon = lambda b: json.dumps(b, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
bundle = lambda answer=ANSWER, **modules: canon({"answer": answer, "modules": modules or {"Proofs.big.Part1": PART}})
read = lambda raw, allowed=3, stem="big", theorem=TH, **kw: judge.read_modules(raw, theorem, stem, allowed, **kw)
a, m, bad = read(bundle())
said(bad is None and a == ANSWER.encode() and m == {"Proofs.big.Part1": PART.encode()}, "bundle: an answer and one module, in the one form, are read")
a, m, bad = read(canon({"answer": ANSWER, "modules": {"Proofs.big.B": "-- ü ∀ 🙂\n", "Proofs.big.A": PART, "Proofs.big.Sub.C": 'def s := "a\\"b\\\\c\\n\\t"\n'}}))
said(bad is None and list(m) == ["Proofs.big.A", "Proofs.big.B", "Proofs.big.Sub.C"] and m["Proofs.big.B"] == "-- ü ∀ 🙂\n".encode(), "bundle: letters outside ASCII, quotes and escapes in a text are read as they are")
a, m, bad = read(canon({"answer": ANSWER, "modules": {}}))
said(bad is None and m == {}, "bundle: one with no module is read")
said(canon({"modules": {"Proofs.big.B": "b", "Proofs.big.A": "a"}, "answer": "x"}) == canon({"answer": "x", "modules": {"Proofs.big.A": "a", "Proofs.big.B": "b"}}), "bundle: the one form does not depend on the order the texts were given in")
good = {"answer": ANSWER, "modules": {"Proofs.big.Part1": PART, "Proofs.big.Part2": "-- é\n"}}
NOT_ONE = [("spaces after the separators", json.dumps(good, ensure_ascii=False, sort_keys=True).encode()), ("keys that are not sorted", json.dumps({"modules": good["modules"], "answer": ANSWER}, ensure_ascii=False, separators=(",", ":")).encode()),
           ("modules that are not sorted", ('{"answer":%s,"modules":{"Proofs.big.Part2":"-- é\\n","Proofs.big.Part1":%s}}' % (json.dumps(ANSWER), json.dumps(PART))).encode()),
           ("a letter outside ASCII written as an escape", json.dumps(good, sort_keys=True, separators=(",", ":")).encode()), ("a letter of ASCII written as an escape", canon(good).replace(b"theorem", b"\\u0074heorem", 1)),
           ("a slash written as an escape", canon({"answer": ANSWER + "-- a/b\n", "modules": {}}).replace(b"a/b", b"a\\/b")), ("a line break after it", canon(good) + b"\n"), ("a space before it", b" " + canon(good)),
           ("a byte order mark", b"\xef\xbb\xbf" + canon(good)), ("a third key", canon(dict(good, note="x"))), ("no modules", canon({"answer": ANSWER})), ("no answer", canon({"modules": {}})),
           ("an answer that is null", canon({"answer": None, "modules": {}})), ("an answer that is a list of lines", canon({"answer": [ANSWER], "modules": {}})), ("modules that are a list", canon({"answer": ANSWER, "modules": [PART]})),
           ("modules that are null", canon({"answer": ANSWER, "modules": None})), ("a module that is null", canon({"answer": ANSWER, "modules": {"Proofs.big.Part1": None}})),
           ("a module that is a map", canon({"answer": ANSWER, "modules": {"Proofs.big.Part1": {"text": PART}}})), ("a module that is a number", canon({"answer": ANSWER, "modules": {"Proofs.big.Part1": 7}})),
           ("a module named twice", ('{"answer":"x","modules":{"Proofs.big.A":"a","Proofs.big.A":"b"}}').encode()), ("an answer given twice", b'{"answer":"x","answer":"y","modules":{}}'),
           ("a list", canon([good])), ("a text", canon("answer")), ("nothing", b""), ("what is not JSON", b"{answer: x}"), ("bytes that are not UTF-8", canon(good).replace("é".encode(), b"\xe9")),
           ("half a letter written as an escape", b'{"answer":"\\ud83d","modules":{}}'), ("a trial's bundle", json.dumps({"statements": "s", "library": None, "implication": "i"}).encode()), ("a file of Lean", ANSWER.encode())]
for label, raw in NOT_ONE:
    why = refused(read, raw)
    said(why is not None and why.startswith("NotABundle"), "bundle: not one, for " + label, (why or "READ AS A BUNDLE")[:70])
said((refused(read, ANSWER) or "").startswith("NotABundle") and (refused(read, None) or "").startswith("NotABundle"), "bundle: not one, for what is not bytes")
# A key given twice is told apart from a bundle that is merely not in its form: it is refused as it is read.
said(all("gives each key once" in (refused(read, raw) or "") for label, raw in NOT_ONE if "twice" in label) and sum("twice" in label for label, _ in NOT_ONE) == 2, "bundle: a key given twice is refused as that, when the bundle is read")
REJECTED = [("a bundle larger than one may be", b" " * (judge.MAX_BUNDLE + 1), "too_large", "8388608"), ("a module larger than a file may be", bundle(**{"Proofs.big.Part1": "-- " + "x" * judge.MAX_ANSWER}), "too_large", "the module Proofs.big.Part1: "),
            ("an answer's file larger than a file may be", bundle(ANSWER + "-- " + "x" * judge.MAX_ANSWER), "too_large", "the file is larger"), ("a module that would run code", bundle(**{"Proofs.big.Part1": PART + "#eval 1\n"}), "runs_code", "the module Proofs.big.Part1: line 2 holds `#eval`"),
            ("a module with a notation", bundle(**{"Proofs.big.Part1": 'notation "x" => 1\n'}), "runs_code", "A module of an answer may run no code while it builds, and may define no notation"),
            ("a module with an attribute that is not on the list", bundle(**{"Proofs.big.Part1": "@[export foo] def x := 1\n"}), "runs_code", "the module Proofs.big.Part1: "),
            ("a module with hidden characters", bundle(**{"Proofs.big.Part1": "def x​ := 1\n"}), "hidden_characters", "the module Proofs.big.Part1: "),
            ("the second of two modules that would run code", bundle(**{"Proofs.big.A": PART, "Proofs.big.B": "run_cmd pure ()\n"}), "runs_code", "the module Proofs.big.B: line 1"),
            ("an answer's file that does not declare the theorem", bundle("theorem G.other : True := trivial\n"), "theorem_missing", "does not declare G.big"),
            ("an answer's file that would run code", bundle(ANSWER + "#eval 1\n"), "runs_code", "An answer may run no code while it builds"),
            ("a module below another answer's module", bundle(**{"Proofs.plain.A": PART}), "module_name", "not named below the answer's own module, Proofs.big"),
            ("a module in the place of the goal's statements", bundle(**{"G.Statements": "abbrev G.big.Statement : Prop := True\n"}), "module_name", "Proofs.big"),
            ("more modules than the manifest asks for", bundle(**{"Proofs.big.M%d" % i: PART for i in range(4)}), "too_many_modules", "at most 3")]
for label, raw, code, words in REJECTED:
    try: got = read(raw)
    except judge.NotABundle as e: got = (None, None, ("NOT A BUNDLE", str(e)))
    said(got[0] is None and got[1] is None and got[2] is not None and got[2][0] == code and words in got[2][1], "bundle: rejected for " + label, "%s: %s" % (got[2][0], got[2][1][:44]) if got[2] else "READ")
a, m, bad = read(bundle("theorem G.big : True := trivial\nnotation \"x\" => 1\n"))
said(bad is None, "bundle: the answer's own file may define notation, as an answer in one file may")
a, m, bad = read(bundle(**{"Proofs.big.Part1": "-- no theorem here\n"}))
said(bad is None, "bundle: a module has no theorem to declare")
got = read(bundle(**{"Proofs.plain.A": "#eval 1\n"}))
said(got[2][0] == "module_name", "bundle: a name is refused before any text is screened")
got = read(bundle(ANSWER + "#eval 1\n", **{"Proofs.big.Part1": "#eval 2\n"}))
said(got[2][0] == "runs_code" and got[2][1].startswith("the module Proofs.big.Part1"), "bundle: the modules are screened before the answer's file")
said(read(bundle(ANSWER + "#eval 1\n", **{"Proofs.big.Part1": "#eval 2\n"}), code=False)[2] is None, "bundle: with the screen off, a text that would run code is read")
said(read(bundle(**{"G.Statements": "x"}), below=False)[2] is None and read(bundle(**{"G.Statements": "x"}), code=False)[2][0] == "module_name", "bundle: the rule for names is turned off by its own switch, and not by the screen's")
said(read(bundle(), allowed=0)[2][0] == "too_many_modules", "bundle: a problem whose manifest asks for no module takes none")

# ---- the answer step, with stand-ins for the build and the export ----
def answer(raw, problem="big", kind="proof", form="modules", fail=(), late=(), extra=(), budget=7200, **kw):
    """build_answer with stand-ins. Returns (the report, the commands, the threads each was given, the goal's files below
    Proofs/ and G/ when the build was asked for, the goal)."""
    global n
    n += 1; g = fresh(extra); out = os.path.join(tmp, "o%d" % n); seen = []
    def files():
        return sorted(os.path.relpath(os.path.join(d, f), g) for top in ("Proofs", "G") for d, _, fs in os.walk(os.path.join(g, top)) for f in fs)
    def stand_in(cmd, goal_, timeout, stdout_to=None, watch=None, **more):
        step = "export" if "leanexport" in cmd else "build"; seen.append((step, list(cmd), more, files(), timeout))
        if stdout_to: open(stdout_to, "wb").write(b"an export\n")
        rc = None if step in late else 1 if step in fail else 0
        return rc, "", "" if rc == 0 else "error: stand-in", 0.0
    keep = (judge.in_sandbox, judge.CGROUP); judge.in_sandbox, judge.CGROUP = stand_in, ""
    try: rep = judge.build_answer(g, problem, kind, raw, budget, out, form=form, **kw)
    except (judge.NotABundle,) + judge.GOAL_ERRORS as e: rep = {"state": "raised", "message": "%s: %s" % (type(e).__name__, e)}
    finally: judge.in_sandbox, judge.CGROUP = keep
    return rep, seen, g, files


THREE = bundle(**{"Proofs.big.Part1": PART, "Proofs.big.Tables.T001": "def G.t1 := 1\n", "Proofs.big.Tables.T002": "def G.t2 := 2\n"})
rep, seen, g, files = answer(THREE)
build = next(s for s in seen if s[0] == "build")
said(rep["state"] == "exported" and [s[0] for s in seen] == ["build", "export"], "answer step: an answer in several files is built and exported", rep.get("message", rep["state"])[:60])
said(build[1] == ["lake", "build", "Proofs.big", "Proofs.big.Part1", "Proofs.big.Tables.T001", "Proofs.big.Tables.T002"], "answer step: the answer's module is built, and every module of the bundle with it", " ".join(build[1])[:60])
said(build[2] == {"threads": judge.MODULE_THREADS} and judge.MODULE_THREADS == 2, "answer step:   with two modules at one time", str(build[2]))
said(build[3] == ["G/Statements.lean", "Proofs/big.lean", "Proofs/big/Part1.lean", "Proofs/big/Tables/T001.lean", "Proofs/big/Tables/T002.lean"], "answer step: each file is written at its name's path before the build, and nothing else is", str(build[3])[:60])
said(open(os.path.join(g, "Proofs/big.lean"), "rb").read() == ANSWER.encode() and open(os.path.join(g, "Proofs/big/Tables/T002.lean"), "rb").read() == b"def G.t2 := 2\n", "answer step:   with the bytes the bundle holds")
said(rep["answer_sha256"] == judge.sha(THREE) and rep["modules"] == 3 and rep["bundle_bytes"] == len(THREE) and rep["answer_form"] == "modules", "answer step: its report names the bundle by its hash, and says how many modules and bytes it held")
said(next(s for s in seen if s[0] == "export")[1][:4] == ["lake", "env", "leanexport", "Proofs.big"] and next(s for s in seen if s[0] == "export")[2] == {}, "answer step: the one export is of the answer's module")
said(build[4] == 7200, "answer step: the build has the budget the run was given", str(build[4]))
rep, seen, g, files = answer(ANSWER.replace("import Proofs.big.Part1\n\n", "").encode(), form="")
said(rep["state"] == "exported" and seen[0][1] == ["lake", "build", "Proofs.big"] and seen[0][2] == {} and "modules" not in rep and "answer_form" not in rep, "answer step: an answer in one file is built as it always was, and the sandbox is asked as it always was")
STALE = [("Proofs/big/Old.lean", "theorem G.old : True := trivial\n"), ("Proofs/big/Tables/T001.lean", "def G.t1 := 0\n"), ("Proofs/plain/Keep.lean", "def keep := 1\n"), ("Proofs/plain.lean", "theorem G.plain : True := trivial\n")]
rep, seen, g, files = answer(THREE, extra=STALE)
said(rep["state"] == "exported" and "Proofs/big/Old.lean" not in seen[0][3] and open(os.path.join(g, "Proofs/big/Tables/T001.lean")).read() == "def G.t1 := 1\n", "answer step: what the goal held under the answer's own module is taken out before the build")
said("Proofs/plain/Keep.lean" in seen[0][3] and "Proofs/plain.lean" in seen[0][3], "answer step:   and another answer's file and modules are left where they are")
rep, seen, g, files = answer(ANSWER.replace("import Proofs.big.Part1\n\n", "").encode(), form="", extra=STALE)
said(rep["state"] == "exported" and not any(f.startswith("Proofs/big/") for f in seen[0][3]) and "Proofs/plain/Keep.lean" in seen[0][3], "answer step: for an answer in one file too: an earlier answer's modules are no part of it")
rep, seen, g, files = answer(canon({"answer": "theorem G.open_neg : ¬ G.open.Statement := G.no\n", "modules": {"Proofs.open_neg.No": "axiom G.no : ¬ G.open.Statement\n"}}), problem="open", kind="refutation")
said(rep["state"] == "exported" and seen[0][1] == ["lake", "build", "Proofs.open_neg", "Proofs.open_neg.No"] and "Proofs/open_neg/No.lean" in seen[0][3], "answer step: a refutation's modules go below Proofs/<id>_neg/", rep.get("message", "")[:60])
rep, seen, g, files = answer(canon({"answer": "theorem G.open_neg : ¬ G.open.Statement := G.no\n", "modules": {"Proofs.open.No": "x"}}), problem="open", kind="refutation")
said(rep.get("reason_code") == "module_name" and seen == [], "answer step:   and not below the proof's", rep.get("message", "")[:60])
NOTHING = [("a module named outside the answer's own module", bundle(**{"Proofs.plain.A": PART}), "module_name"), ("a module named as the goal's statements", bundle(**{"G.Statements": "abbrev G.big.Statement : Prop := False\n"}), "module_name"),
           ("more modules than the manifest asks for", bundle(**{"Proofs.big.M%d" % i: PART for i in range(4)}), "too_many_modules"), ("a module that would run code", bundle(**{"Proofs.big.Part1": "#eval 1\n"}), "runs_code"),
           ("an answer's file that does not declare the theorem", bundle("theorem G.other : True := trivial\n"), "theorem_missing"), ("a bundle larger than one may be", b" " * (judge.MAX_BUNDLE + 1), "too_large")]
for label, raw, code in NOTHING:
    rep, seen, g, files = answer(raw, extra=STALE)
    said(rep.get("state") == "rejected" and rep.get("reason_code") == code and seen == [] and files() == ["G/Statements.lean"] + sorted(f for f, _ in STALE) and open(os.path.join(g, "G/Statements.lean")).read() == "abbrev G.big.Statement : Prop := True\n",
         "answer step: rejected for %s, with nothing built and the goal as it was" % label, "%s %s" % (rep.get("state"), rep.get("reason_code", rep.get("message", ""))[:40]))
    said(rep.get("answer_sha256") == judge.sha(raw), "answer step:   and the report still names what was fetched by its hash")
rep, seen, g, files = answer(bundle(), problem="plain", form="modules")
said(rep.get("reason_code") in ("too_many_modules", "module_name") and seen == [], "answer step: a problem whose manifest asks for nothing takes no answer in several files", rep.get("reason_code", rep.get("message", ""))[:40])
rep, seen, g, files = answer(canon({"answer": "theorem G.plain : G.plain.Statement := trivial\n", "modules": {"Proofs.plain.A": PART}}), problem="plain")
said(rep.get("reason_code") == "too_many_modules" and "none" in rep.get("message", "") and seen == [], "answer step:   whatever its modules are named", rep.get("message", "")[:60])
rep, seen, g, files = answer(canon({"answer": "theorem G.long : G.long.Statement := trivial\n", "modules": {"Proofs.long.A": PART}}), problem="long")
said(rep.get("reason_code") == "too_many_modules" and seen == [], "answer step: nor does one whose manifest asks for a longer budget and for no module")
for label, raw in (("what is no bundle", b"{}"), ("an answer in one file, sent as a bundle", ANSWER.encode()), ("a bundle with spaces", json.dumps({"answer": ANSWER, "modules": {}}).encode())):
    rep, seen, g, files = answer(raw)
    said(rep["state"] == "raised" and rep["message"].startswith("NotABundle") and seen == [] and files() == ["G/Statements.lean"], "answer step: %s is no rejection of the answer: the step raises, and writes nothing" % label, rep["message"][:50])
rep, seen, g, files = answer(bundle(), problem="own", kind="cut")
said(rep["state"] == "raised" and "only a proof or a refutation" in rep["message"] and seen == [], "answer step: a cut does not come in several files", rep.get("message", "")[:60])
rep, seen, g, files = answer(bundle(), form="archive")
said(rep["state"] == "raised" and "unknown form" in rep["message"] and seen == [], "answer step: nor does anything come in a form the judge does not know")
for label, kw, code in (("a module that does not build", dict(fail={"build"}), "build_failed"), ("a build that does not end in time", dict(late={"build"}), "timeout"), ("an export that fails", dict(fail={"export"}), "export_failed")):
    rep, seen, g, files = answer(THREE, **kw)
    said(rep.get("reason_code") == code, "answer step: %s is rejected as for any answer" % label, rep.get("reason_code", rep.get("message", ""))[:40])
# The corpus builds in the goal it was given, and puts back what was there.
rep, seen, g, files = answer(THREE, extra=STALE, restore=True)
said(rep["state"] == "exported" and "Proofs/big/Old.lean" not in seen[0][3] and "Proofs/big/Part1.lean" in seen[0][3], "answer step: for the corpus, the earlier modules are out of the way while the answer is built")
said(files() == ["G/Statements.lean"] + sorted(f for f, _ in STALE) and open(os.path.join(g, "Proofs/big/Tables/T001.lean")).read() == "def G.t1 := 0\n", "answer step:   and are put back afterwards, with nothing of the answer left", str(files())[:60])
rep, seen, g, files = answer(bundle(**{"G.Statements": "abbrev G.big.Statement : Prop := False\n", "Extra.New": "def e := 1\n"}), restore=True, below=False)
said(rep["state"] == "exported" and "Extra.New" in seen[0][1] and open(os.path.join(g, "G/Statements.lean")).read() == "abbrev G.big.Statement : Prop := True\n" and not os.path.exists(os.path.join(g, "Extra/New.lean")),
     "answer step: for the corpus, with the rule for names off, a file of the goal's that a module stood on is put back")

# ---- the verdict ----
EXPORTED = {"state": "exported", "answer_sha256": "a" * 64, "export_bytes": 10, "seconds": 1.0, "modules": 3, "answer_form": "modules", "bundle_bytes": 99}


def verdict(report, options=(), plan_problem="big"):
    """The verdict step, with the controls and Lean's judge replaced by stand-ins. Returns (the verdict, what the judge was asked)."""
    d = tempfile.mkdtemp(dir=tmp); ch = os.path.join(d, "challenge.ndjson"); asked = []
    open(ch, "w").write("a challenge's export\n"); fp = judge.sha_file(ch); pl = judge.plan(goal, plan_problem, "proof")
    json.dump({x: pl[x] for x in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "asks") if x in pl}, open(os.path.join(d, "plan.json"), "w"))
    json.dump(report, open(os.path.join(d, "answer.json"), "w"))
    if report.get("state") == "exported": open(os.path.join(d, "solution.ndjson"), "w").write("an export\n")
    keep = (judge.controls, judge.judge_exports, sys.argv); out = io.StringIO()
    judge.controls = lambda after=False: (True, {})
    judge.judge_exports = lambda *a: (asked.append(a), ("accepted", "accepted", judge.OK_LINE, 1.0, "", []))[1]
    sys.argv = ["judge.py", "verdict", "--plan", os.path.join(d, "plan.json"), "--fingerprint", fp, "--challenge", ch, "--answer-dir", d, "--jobs", "challenge=success,answer=success", "--answer-sha256", "a" * 64, "--kind", "proof", "--problem", plan_problem] + list(options)
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()): judge.main()
    except (Exception, SystemExit) as e: return {"outcome": "NO VERDICT", "reason_code": "%s: %s" % (type(e).__name__, e)}, asked   # noqa: BLE001 - a step that raises has given no verdict
    finally: judge.controls, judge.judge_exports, sys.argv = keep
    return json.loads(out.getvalue()), asked


V, asked = verdict(EXPORTED, ["--answer-form", "modules", "--budget", "7200"])
said(V["outcome"] == "accepted" and len(asked) == 1 and asked[0][3] == 7200, "verdict: an answer in several files is judged as any answer is, from the two exports, in the budget the run was given", V["reason_code"][:50])
said(V["answer_form"] == "modules" and V["budget_seconds"] == 7200 and V["answer_job"]["modules"] == 3, "verdict: it says the form, the budget and how many modules the answer job wrote")
V, asked = verdict({"state": "exported", "answer_sha256": "a" * 64}, [])
said(V["outcome"] == "accepted" and V["answer_form"] is None and V["budget_seconds"] == 900 and "modules" not in V["answer_job"], "verdict: of an answer in one file it says no form, and names no modules")
for label, lie in (("a text", "many"), ("a number below zero", -1), ("more than there can be", 10 ** 9), ("a truth value", True), ("a list", [3])):
    V, _ = verdict(dict(EXPORTED, modules=lie), ["--answer-form", "modules"])
    said(V["outcome"] == "accepted" and V["answer_job"]["modules"] is None, "verdict: a number of modules that is %s is not passed on" % label)
for code in ("module_name", "too_many_modules", "too_large", "runs_code"):
    V, asked = verdict({"state": "rejected", "reason_code": code, "message": "the answer job's words", "answer_sha256": "a" * 64}, ["--answer-form", "modules"])
    said((V["outcome"], V["reason_code"], V.get("decided_by")) == ("rejected", code, "answer job") and asked == [], "verdict: the answer job's rejection for `%s` is a rejection" % code)
V, asked = verdict({"state": "fault", "reason_code": "bundle", "message": "the bundle is not in its one form", "answer_sha256": "a" * 64}, ["--answer-form", "modules"])
said((V["outcome"], V["reason_code"], V.get("fault_kind")) == ("fault", "bundle", "answer_side") and asked == [], "verdict: a bundle that is not one is a fault, and no rejection")
V, _ = verdict(EXPORTED, ["--answer-form", "archive"])
said(V["outcome"] == "NO VERDICT", "verdict: a form the judge does not know gets no verdict from it")

# ---- a goal check and a large answer ----
LARGE = [("Proofs/big.lean", ANSWER), ("Proofs/big/Part1.lean", PART), ("Proofs/plain.lean", "theorem G.plain : G.plain.Statement := trivial\n"), ("Proofs/long.lean", "theorem G.long : G.long.Statement := trivial\n"),
         ("Proofs/open_neg.lean", "theorem G.open_neg : ¬ G.open.Statement := sorry\n"), ("Proofs/open_neg/No.lean", "def no := 1\n"), ("Cuts/own.lean", "theorem G.big_by_two (h1 : G.plain.Statement) (h2 : G.long.Statement) : G.big.Statement := trivial\n")]
g = fresh(LARGE)
said(goal_check.all_answers_in(g) == ["Proofs/big.lean", "Proofs/long.lean", "Proofs/open_neg.lean", "Proofs/plain.lean", "Cuts/own.lean"], "goal check: a module is no answer file of the goal", str(goal_check.all_answers_in(g))[:60])
said(goal_check.carried_in(g) == ["Proofs/big.lean", "Proofs/long.lean", "Proofs/open_neg.lean"], "goal check: an answer with modules, and an answer to a problem that asks for a longer budget, is a large answer", str(goal_check.carried_in(g))[:60])
said(goal_check.answers_in(g) == ["Proofs/plain.lean", "Cuts/own.lean"], "goal check:   and the build step is given the others")
g2 = fresh([("Proofs/open.lean", "theorem G.open : G.open.Statement := trivial\n"), ("Proofs/plain.lean", "x"), ("Proofs/gone.lean", "x"), ("Cuts/own.lean", "x"), ("Cuts/own/Part.lean", "x"), ("Cuts/long.lean", "x"), ("Cuts/big.lean", "x"), ("Proofs/big/", None)])
said(goal_check.carried_in(g2) == [] and goal_check.answers_in(g2) == ["Proofs/gone.lean", "Proofs/open.lean", "Proofs/plain.lean", "Cuts/big.lean", "Cuts/long.lean", "Cuts/own.lean"],
     "goal check: one file, to a problem that asks for modules and no longer budget, is built; so is a cut, whatever lies beside it and whatever problem has its name", str(goal_check.carried_in(g2)))
g3 = fresh([("Proofs/plain.lean", "x"), ("proving-ground/problems/plain.toml", "this is not TOML ["), ("Proofs/plain/A.lean", "x")])
said(goal_check.carried_in(g3) == ["Proofs/plain.lean"] and goal_check.carried_in(fresh([("Proofs/plain.lean", "x"), ("proving-ground/problems/plain.toml", "this is not TOML [")])) == [], "goal check: a manifest that cannot be read asks for nothing here")
built = []
def stand_in(cmd, goal_, timeout, stdout_to=None, watch=None, **more):
    built.append(cmd[-1]); return 0, "", "", 0.0
keep = (judge.in_sandbox, judge.controls, judge.CGROUP); judge.in_sandbox, judge.controls, judge.CGROUP = stand_in, (lambda after=False: (True, {})), ""
try:
    B = goal_check.plain_build(g, 1500, 6000); built_whole = list(built); del built[:]
    B0 = goal_check.plain_build(g, 1500, 6000, shard=0); B_none = goal_check.plain_build(g2, 1500, 6000)
finally: judge.in_sandbox, judge.controls, judge.CGROUP = keep
said(B["state"] == "done" and built_whole == ["Proofs.plain", "Cuts.own"] and B["files"] == 2, "goal check: the build step builds no large answer", str(built_whole))
said(B["carried_over"] == ["Proofs/big.lean", "Proofs/long.lean", "Proofs/open_neg.lean"] and B["not_building"] == [] and B["not_reached"] == [], "goal check:   and names each as carried over, in neither of the other lists")
said(B0["carried_over"] == B["carried_over"] and B0["shard"] == build_shards.plan(goal_check.answers_in(g))[0] and B0["files"] == 2, "goal check: a worker's share is counted without them, as the plan of the workers counts it")
said("carried_over" not in B_none, "goal check: a build with no large answer says nothing of them")
FP = {"big": "1" * 64, "long": "2" * 64, "plain": "3" * 64, "open": "4" * 64}
ENV = {"CHECK": "c1", "CHECK_KIND": "nightly", "PG_GOAL_REPOSITORY": "colpg/x", "PG_GOAL_COMMIT": "a" * 40, "STATE": "passed", "REASON": "passed", "MESSAGE": json.dumps("made"), "LEAN": json.dumps("Lean"),
       "FINGERPRINTS": json.dumps(FP), "NEGATIONS": json.dumps({"open": "5" * 64}), "CUTS": json.dumps({"own": "6" * 64}), "FAILED": "[]", "EXTRA": "{}", "EXTRA_REFUSED": "[]", "BUILD": "all"}
JOBS = {"fingerprints": "success", "build": "success"}
R = goal_check.report(ENV, JOBS, B)
said(R["outcome"] == "passed" and R["carried_over"] == ["Proofs/big.lean", "Proofs/long.lean", "Proofs/open_neg.lean"] and R["plain_build"] == {"did_not_build": 0, "not_reached": 0, "carried_over": 3}, "report: the large answers are listed as carried over, and counted", str(R.get("plain_build")))
said(R["not_building"] == [] and R["not_reached"] == [], "report:   and are in neither of the other lists")
R = goal_check.report(ENV, JOBS, B_none)
said(R["outcome"] == "passed" and "carried_over" not in R and R["plain_build"] == {"did_not_build": 0, "not_reached": 0}, "report: with no large answer, the report is as it always was")
lie = dict(B, carried_over=["Proofs/big.lean", "Cuts/own.lean", "Proofs/nothing.lean", "Proofs/big/Part1.lean", "../x", 7, "Proofs/plain.lean", "Proofs/long.lean"], not_building=["Proofs/plain.lean"], not_reached=["Proofs/long.lean"])
R = goal_check.report(ENV, JOBS, lie)
said(R["carried_over"] == ["Proofs/big.lean"] and R["not_building"] == ["Proofs/plain.lean"] and R["not_reached"] == ["Proofs/long.lean"], "report: only a proof or a refutation of the goal is listed as carried over, and none that is in another list", str(R["carried_over"]))
R = goal_check.report(ENV, JOBS, dict(B, carried_over="Proofs/big.lean"))
said(R["outcome"] == "passed" and "carried_over" not in R, "report: a list of them that is no list is not read")
# The workers' reports, put together.
root = tempfile.mkdtemp(dir=tmp); names = ["Proofs/p%02d.lean" % i for i in range(60)]; planned = build_shards.plan(names)
from pathlib import Path
for i, spec in enumerate(planned):
    os.makedirs(os.path.join(root, "plain-build-%d" % i)); part = {"kind": goal_check.BUILD_KIND, "state": "done", "shard": spec, "files": spec["files"], "not_building": [], "not_reached": []}
    if i == 1: part["carried_over"] = ["Proofs/big.lean"]
    json.dump(part, open(os.path.join(root, "plain-build-%d" % i, "build.json"), "w"))
got = build_shards.collect(Path(root), planned, goal_check.BUILD_KIND)
said(len(planned) == 2 and got["carried_over"] == ["Proofs/big.lean"], "workers: what one worker names as carried over is in the report put together")
part = json.load(open(os.path.join(root, "plain-build-1", "build.json"))); del part["carried_over"]; json.dump(part, open(os.path.join(root, "plain-build-1", "build.json"), "w"))
said("carried_over" not in build_shards.collect(Path(root), planned, goal_check.BUILD_KIND), "workers:   and with none named, nothing is said")
part["carried_over"] = "Proofs/big.lean"; json.dump(part, open(os.path.join(root, "plain-build-1", "build.json"), "w"))
try: build_shards.collect(Path(root), planned, goal_check.BUILD_KIND); got = "READ"
except ValueError as e: got = str(e)
said(got.startswith("invalid list of large answers"), "workers:   and a list that is no list makes the report unreadable", got[:50])

# ---- the inputs of a check ----
GOOD = {"SUBMISSION": "s-1", "PG_GOAL_REPOSITORY": "colpg/x", "PG_GOAL_COMMIT": "a" * 40, "PROBLEM": "big", "ANSWER_KIND": "proof",
        "ANSWER_URL": "https://%s/x" % next(l.strip() for l in open(os.path.join(os.path.dirname(HERE), "allowed-answer-hosts.txt")) if l.strip() and not l.startswith("#")),
        "ANSWER_SHA256": "a" * 64, "BUDGET": "900", "ANSWER_FORM": ""}
GIVEN = {"CUT_PARENT": "big", "CUT_CHILDREN": "plain,long", "CUT_THEOREM": "G.big_by_two"}
TRIAL = {"ANSWER_KIND": "cut_trial", "PROBLEM": "t", "CUT_PARENT": "big", "CUT_CHILDREN": "n1,plain", "CUT_THEOREM": "ProvingGround.Cuts.t", "NEW_CHILDREN": '{"n1": "N.One"}'}
INPUTS = [("an answer in one file, with the form left empty", {}, 0), ("an answer in one file, with no form given at all", {"ANSWER_FORM": None}, 0), ("a proof in several files", {"ANSWER_FORM": "modules"}, 0),
          ("a refutation in several files", {"ANSWER_FORM": "modules", "ANSWER_KIND": "refutation"}, 0), ("a cut in several files", {"ANSWER_FORM": "modules", "ANSWER_KIND": "cut", "PROBLEM": "own"}, 2),
          ("a cut that is given, in several files", dict(GIVEN, ANSWER_FORM="modules", ANSWER_KIND="cut", PROBLEM="t"), 2), ("a trial in several files", dict(TRIAL, ANSWER_FORM="modules"), 2), ("a trial, as before", TRIAL, 0),
          ("a form of another name", {"ANSWER_FORM": "archive"}, 2), ("the form in capitals", {"ANSWER_FORM": "Modules"}, 2), ("the form with a space after it", {"ANSWER_FORM": "modules "}, 2),
          ("the form twice", {"ANSWER_FORM": "modulesmodules"}, 2), ("a form that is a command", {"ANSWER_FORM": "$(id)"}, 2), ("a form that is an option of the judge", {"ANSWER_FORM": "--out"}, 2),
          ("a form with a line break", {"ANSWER_FORM": "modules\nmodules"}, 2), ("a budget of 60", {"BUDGET": "60"}, 0), ("a budget of 59", {"BUDGET": "59"}, 2), ("a budget of 1500", {"BUDGET": "1500"}, 0),
          ("a budget of 1501", {"BUDGET": "1501"}, 0), ("a budget of 18000", {"BUDGET": "18000"}, 0), ("a budget of 18001", {"BUDGET": "18001"}, 2), ("a budget of 99999", {"BUDGET": "99999"}, 2),
          ("a budget of six digits", {"BUDGET": "100000"}, 2), ("a budget with a zero before it", {"BUDGET": "07200"}, 2), ("a budget with a sign", {"BUDGET": "+7200"}, 2), ("a budget with a fraction", {"BUDGET": "7200.0"}, 2),
          ("a budget in another notation", {"BUDGET": "1e4"}, 2), ("a budget that is a command", {"BUDGET": "$(id)"}, 2), ("no budget", {"BUDGET": ""}, 2),
          ("a long budget for an answer in several files", {"BUDGET": "18000", "ANSWER_FORM": "modules"}, 0), ("a long budget for an answer in one file", {"BUDGET": "18000"}, 0)]
for label, change, want in INPUTS:
    env = dict(GOOD, **change); env = {k: v for k, v in env.items() if v is not None}
    rc = subprocess.run(["bash", os.path.join(HERE, "inputs.sh")], env=dict({"PATH": os.environ["PATH"]}, **env), capture_output=True, text=True)
    said(rc.returncode == want, "check inputs: " + label, (rc.stdout.strip().split("\n") or [""])[-1][:52])

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
