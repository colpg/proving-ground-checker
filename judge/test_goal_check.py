"""Checks goal_check.py without Lean: what it refuses a goal for before it builds anything, how
the fingerprints step and the build step end when a challenge or an answer does not build, what
the report says for each way the two jobs can end, and the patterns of the workflow's inputs.

The steps that run `lake` are replaced here by stand-ins, so that each ending can be produced on
demand. test_goal_run.py runs the real steps on a real goal.
Run it with: python3 judge/test_goal_check.py"""
import contextlib, io, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import goal_check as G, goal_lie as L, judge  # noqa: E402

tmp = tempfile.mkdtemp(); wrong = 0; n = 0


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-66s %s" % ("ok" if good else "WRONG", label, note))


# ---- small goals, made here ----
PROBLEM = 'id = "%s"\nkind = "%s"\ntheorem = "G.%s"\nstatement = "G.%s.Statement"\n'
CUT = 'id = "c"\nparent = "a"\nchildren = ["b"]\ntheorem = "G.c"\n'


def goal(toolchain="leanprover/lean4:v4.36.0\n", packages=(), lakefile='name = "g"\n', problems=(("a", "prove"), ("b", "settle")), cuts=(("c", CUT),), extra=()):
    """A goal directory with the files precheck reads. `extra` is (path, text) pairs written last."""
    global n
    n += 1; d = os.path.join(tmp, "g%d" % n); os.makedirs(os.path.join(d, "proving-ground", "problems")); os.makedirs(os.path.join(d, "proving-ground", "cuts"))
    put = lambda rel, text: (os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True), open(os.path.join(d, rel), "w", encoding="utf-8").write(text))
    if toolchain is not None: put("lean-toolchain", toolchain)
    if packages is not None: put("lake-manifest.json", json.dumps({"version": "1.3.0", "packages": list(packages)}))
    put("lakefile.toml", lakefile)
    put("proving-ground/goal.toml", 'statements = "G.Statements"\npermitted_axioms = ["propext", "Quot.sound", "Classical.choice"]\n')
    for i, kind in problems: put("proving-ground/problems/%s.toml" % i, PROBLEM % (i, kind, i, i))
    for c, text in cuts: put("proving-ground/cuts/%s.toml" % c, text)
    for rel, text in extra: put(rel, text)
    return d


PRECHECK = [
    ("a goal with a problem, a settle problem and a cut", goal(), None),
    ("no lean-toolchain file", goal(toolchain=None), "lean_release"),
    ("a toolchain that is not a release", goal(toolchain="leanprover/lean4:nightly-2026-01-01\n"), "lean_release"),
    ("a release that is not on the allow-list", goal(toolchain="leanprover/lean4:v4.35.0\n"), "lean_release_not_allowed"),
    ("no lake-manifest.json", goal(packages=None), "dependencies_refused"),
    ("a dependency that is not on the allow-list", goal(packages=[{"name": "x", "type": "git", "url": "https://github.com/someone/else", "rev": "a" * 40}]), "dependencies_refused"),
    ("a lakefile.lean, which is code", goal(extra=[("lakefile.lean", "-- code\n")]), "dependencies_refused"),
    ("a manifest whose id is not its file name", goal(extra=[("proving-ground/problems/a.toml", PROBLEM % ("z", "prove", "a", "a"))]), "manifest_unreadable"),
    ("a manifest that is not TOML", goal(extra=[("proving-ground/problems/a.toml", "id = \n")]), "manifest_unreadable"),
    ("a theorem name that is more than a name", goal(extra=[("proving-ground/problems/a.toml", 'id = "a"\nkind = "prove"\ntheorem = "G.a := sorry"\nstatement = "G.a.Statement"\n')]), "manifest_unreadable"),
    ("a problem whose id ends in _neg", goal(problems=(("a", "prove"), ("a_neg", "prove")), cuts=()), "manifest_unreadable"),
    ("a problem whose id starts with cut_", goal(problems=(("cut_a", "prove"),), cuts=()), "manifest_unreadable"),
    ("a problem whose id starts with check_", goal(problems=(("check_a", "prove"),), cuts=()), "manifest_unreadable"),
    ("a problem file whose name is not an identifier", goal(extra=[("proving-ground/problems/Big.toml", PROBLEM % ("Big", "prove", "a", "a"))]), "manifest_unreadable"),
    ("a cut that names a child the goal does not have", goal(cuts=(("c", CUT.replace('["b"]', '["nope"]')),)), "manifest_unreadable"),
    ("a cut whose children are not a list of names", goal(cuts=(("c", CUT.replace('["b"]', "7")),)), "manifest_unreadable"),
    ("no problem at all", goal(problems=(), cuts=()), "no_problems"),
]
for label, d, want in PRECHECK:
    refused, found = G.precheck(d)
    got = refused[0] if refused else None
    said(got == want, "precheck: " + label, "passed" if refused is None else "%s: %s" % (refused[0], refused[1][:60]))
refused, found = G.precheck(goal())
said(found == {"problems": ["a", "b"], "settle": ["b"], "cuts": ["c"]}, "precheck: it names the problems, the settle problems and the cuts", str(found))

# ---- the fingerprints step and the build step, with stand-ins for everything that runs `lake` ----
real = (judge.controls, judge.make_challenge, judge.in_sandbox, judge.oom_kills)
H = lambda ident, kind: ("%s/%s" % (ident, kind)).encode().hex().ljust(64, "0")[:64]


def stand_in(controls=(True, True), fail=(), slow=0.0, oom=(), slow_given=0.0, clock=()):
    """Controls that pass or fail before and after; challenges and answers that fail by name. `slow` is the
    seconds every challenge takes, and `slow_given` the seconds the challenge of a cut that was given takes."""
    count = {"oom": 0}
    judge.controls = lambda after=False: (controls[1] if after else controls[0], {})
    def make(goal_, ident, kind, out, seconds=1500, cut=None):
        if slow or (slow_given and cut is not None): G.time.sleep(slow or slow_given)
        assert (ident, kind) not in fail, "the challenge does not build (exit 1): stand-in"
        return {"fingerprint": H(ident, kind), "seconds": 0.0, "export_bytes": 1000}
    def build(cmd, goal_, timeout, stdout_to=None, watch=None):
        if cmd[-1] in oom: count["oom"] += 1
        return (None if cmd[-1] in clock else 1 if cmd[-1] in fail else 0), "", "", 0.0      # None: the time limit, as judge.run gives it
    judge.make_challenge, judge.in_sandbox, judge.oom_kills = make, build, (lambda: count["oom"])


def quiet(step, *args):
    """A step's findings, without the lines it prints as it goes."""
    with contextlib.redirect_stdout(io.StringIO()): return step(*args)


bare = goal()
stand_in()
F = quiet(G.fingerprints, bare, 600)
said(F["state"] == "passed" and F["fingerprints"] == {"a": H("a", "proof"), "b": H("b", "proof")} and F["negation_fingerprints"] == {"b": H("b", "refutation")} and F["cut_fingerprints"] == {"c": H("c", "cut")},
     "fingerprints: every problem, every settle problem's negation, every cut", "%s, %d + %d + %d" % (F["state"], len(F["fingerprints"]), len(F["negation_fingerprints"]), len(F["cut_fingerprints"])))
none = lambda F: not any(F[m] for m in G.MAPS)
for label, kw, state, code in [
    ("a challenge that does not build fails the goal", dict(fail={("a", "proof")}), "failed", "challenge_does_not_build"),
    ("a negation that does not build fails the goal", dict(fail={("b", "refutation")}), "failed", "challenge_does_not_build"),
    ("a cut's challenge that does not build fails the goal", dict(fail={("c", "cut")}), "failed", "challenge_does_not_build"),
    ("a control that fails before the challenges is a fault", dict(controls=(False, True)), "fault", "controls"),
    ("a control that fails after them is a fault, whatever was built", dict(controls=(True, False)), "fault", "controls_after"),
    ("  and a fault, not a failure, when a challenge did not build either", dict(controls=(True, False), fail={("a", "proof")}), "fault", "controls_after"),
]:
    stand_in(**kw); F = quiet(G.fingerprints, bare, 600)
    said((F["state"], F["reason_code"]) == (state, code) and none(F), "fingerprints: " + label, "%s %s, %s" % (F["state"], F["reason_code"], "no fingerprints" if none(F) else "FINGERPRINTS GIVEN"))
stand_in(fail={("a", "proof")}); F = quiet(G.fingerprints, bare, 600)
said(F["failed_challenges"] == [{"id": "a", "kind": "proof", "message": "the challenge does not build (exit 1): stand-in"}], "fingerprints:   and the challenge that did not build is named", str(F["failed_challenges"])[:70])
stand_in(slow=1.2); F = quiet(G.fingerprints, bare, 2)
said((F["state"], F["reason_code"]) == ("failed", "challenges_out_of_time") and none(F), "fingerprints: challenges not reached inside the time fail the goal", "%s %s" % (F["state"], F["reason_code"]))
stand_in(); keep = G.MAX_OUTPUT; G.MAX_OUTPUT = 100; F = quiet(G.fingerprints, bare, 600); G.MAX_OUTPUT = keep
said((F["state"], F["reason_code"]) == ("failed", "too_many_problems") and none(F), "fingerprints: more than fits in a job output is refused whole", "%s %s" % (F["state"], F["reason_code"]))
held = goal(extra=[("Proofs/a.lean", "theorem G.a : True := trivial\n")]); stand_in(); F = quiet(G.fingerprints, held, 600)
said((F["state"], F["reason_code"]) == ("fault", "answers_present") and none(F), "fingerprints: a goal that still holds an answer is not touched", "%s %s" % (F["state"], F["reason_code"]))
stand_in(); F = quiet(G.fingerprints, goal(toolchain="leanprover/lean4:v4.35.0\n"), 600)
said((F["state"], F["reason_code"]) == ("failed", "lean_release_not_allowed"), "fingerprints: a goal the precheck refuses has failed", "%s %s" % (F["state"], F["reason_code"]))
# A mistake of the checker's own must stop the step, which the report reads as a fault. Counted as
# a challenge that does not build, it would blame the goal: a stand-in that leaves a field out did
# exactly that once.
stand_in(); judge.make_challenge = lambda *a, **kw: {"fingerprint": "0" * 64, "seconds": 0.0}
try: F = quiet(G.fingerprints, bare, 600); stopped = False
except KeyError: stopped = True
said(stopped, "fingerprints: a mistake of the checker's own stops the step, and is not the goal's", "it raised" if stopped else "%s %s" % (F["state"], F["reason_code"]))

# ---- cuts that are given beside the goal's own: each gets a fingerprint or a reason, and none can fail the goal ----
three = goal(problems=(("a", "prove"), ("b", "settle"), ("d", "prove")))
X = lambda i, parent="a", children=("b", "d"), theorem="G.x": {"id": i, "parent": parent, "children": list(children), "theorem": theorem}
OWN = {"fingerprints": {"a": H("a", "proof"), "b": H("b", "proof"), "d": H("d", "proof")}, "negation_fingerprints": {"b": H("b", "refutation")}, "cut_fingerprints": {"c": H("c", "cut")}}
own = lambda F: all(F[m] == OWN[m] for m in G.MAPS)
why = lambda F: [(r["id"], r["reason_code"]) for r in F["extra_cuts_refused"]]
stand_in(); F = quiet(G.fingerprints, three, 600, [X("x1"), X("x2", children=("d", "b"))])
said(F["state"] == "passed" and own(F) and F["extra_cut_fingerprints"] == {"x1": H("x1", "cut"), "x2": H("x2", "cut")} and F["extra_cuts_refused"] == [], "given cuts: each gets a fingerprint, beside the goal's own",
     "%s, %d given, %s" % (F["state"], len(F["extra_cut_fingerprints"]), F["message"][-48:]))
stand_in(); F = quiet(G.fingerprints, three, 600, [])
said(F["state"] == "passed" and own(F) and F["extra_cut_fingerprints"] == {} and F["extra_cuts_refused"] == [] and "given" not in F["message"], "given cuts: with none given, nothing is said of any", F["message"])
for label, cuts_, fail_, want in [
    ("one that names a child the goal does not have is unreadable", [X("x1", children=("b", "nope")), X("x2")], (), [("x1", "unreadable")]),
    ("one that names a parent the goal does not have is unreadable", [X("x1", parent="nope"), X("x2")], (), [("x1", "unreadable")]),
    ("one under the id of a cut of the goal's own is unreadable", [X("c"), X("x2")], (), [("c", "unreadable")]),
    ("one whose challenge does not build is named so", [X("x1"), X("x2")], {("x1", "cut")}, [("x1", "challenge_does_not_build")]),
]:
    stand_in(fail=fail_); F = quiet(G.fingerprints, three, 600, cuts_)
    said(F["state"] == "passed" and own(F) and why(F) == want and F["extra_cut_fingerprints"] == {"x2": H("x2", "cut")}, "given cuts: " + label, "%s; refused %s; fingerprints for %s" % (F["state"], why(F), sorted(F["extra_cut_fingerprints"])))
# The first given cut takes 1.2 of the 2 seconds, and less than one is left for the second: it is not reached, and the goal has passed.
stand_in(slow_given=1.2); F = quiet(G.fingerprints, three, 2, [X("x1"), X("x2")])
said(F["state"] == "passed" and own(F) and why(F) == [("x2", "not_reached")] and F["extra_cut_fingerprints"] == {"x1": H("x1", "cut")}, "given cuts: one not reached inside the time is named so, and the goal has passed", "%s; %s" % (F["state"], why(F)))
for label, kw, state in [("a goal that failed says nothing of them", dict(fail={("a", "proof")}), "failed"), ("a fault says nothing of them", dict(controls=(True, False)), "fault")]:
    stand_in(**kw); F = quiet(G.fingerprints, three, 600, [X("x1"), X("x2", children=("b", "nope"))])
    said(F["state"] == state and none(F) and F["extra_cut_fingerprints"] == {} and F["extra_cuts_refused"] == [], "given cuts: " + label, F["state"])
# The reader of the input. Each of these must be refused before any job goes on.
GIVEN_BAD = [("not JSON", "{"), ("not a list", "{}"), ("a cut that is no object", "[1]"), ("a field too many", json.dumps([dict(X("x1"), more=1)])), ("a field too few", json.dumps([{"id": "x1", "parent": "a", "children": ["b", "d"]}])),
             ("an id that is no identifier", json.dumps([X("X 1")])), ("an id given twice", json.dumps([X("x1"), X("x1")])), ("no child", json.dumps([X("x1", children=())])),
             ("thirteen children", json.dumps([X("x1", children=["k%d" % i for i in range(13)])])), ("a child named twice", json.dumps([X("x1", children=("b", "b"))])),
             ("a child that is the parent", json.dumps([X("x1", children=("a", "b"))])), ("children that are a string", json.dumps([dict(X("x1"), children="b,d")])),
             ("a theorem that is more than a name", json.dumps([X("x1", theorem="G.x := sorry")])), ("a theorem with a line break", json.dumps([X("x1", theorem="G.x\ntheorem y")])),
             ("a parent that is a number", json.dumps([dict(X("x1"), parent=7)])), ("more cuts than a check takes", json.dumps([X("x%d" % i) for i in range(G.MAX_EXTRA + 1)])),
             ("a text longer than an input can be", " " * (G.MAX_EXTRA_TEXT + 1))]
for label, text in GIVEN_BAD:
    try: G.read_extra_cuts(text); refused_ = None
    except AssertionError as e: refused_ = str(e)
    said(refused_ is not None, "given cuts: the input is refused for " + label, (refused_ or "READ")[:60])
said(G.read_extra_cuts("") == [] and G.read_extra_cuts(json.dumps([X("x1"), X("x2", children=["k%d" % i for i in range(12)])]))[1]["children"][11] == "k11", "given cuts: no input is no cut, and twelve children are read", "")
said(G.read_extra_cuts(json.dumps([X("x1", children=("b",))])) == [X("x1", children=("b",))], "given cuts: one child is read", "")

# ---- a check that is asked to keep to some problems: their challenges, their negations', and those of the cuts that name one ----
CUT2, CUT3 = 'id = "c2"\nparent = "d"\nchildren = ["e", "f"]\ntheorem = "G.c2"\n', 'id = "c3"\nparent = "f"\nchildren = ["a"]\ntheorem = "G.c3"\n'
five = goal(problems=(("a", "prove"), ("b", "settle"), ("d", "prove"), ("e", "settle"), ("f", "prove")), cuts=(("c", CUT), ("c2", CUT2), ("c3", CUT3)))
maps = lambda F: tuple(sorted(F[m]) for m in G.MAPS)
stand_in(); W = quiet(G.fingerprints, five, 600)
said(W["state"] == "passed" and maps(W) == (["a", "b", "d", "e", "f"], ["b", "e"], ["c", "c2", "c3"]) and "of the" not in W["message"], "only: with none named, every challenge of the goal is made, as before", W["message"])
for label, only_, want in [
    ("a problem that is a cut's parent: its challenge and that cut's", ["d"], (["d"], [], ["c2"])),
    ("a problem to settle that is a cut's child: its challenge, its negation's and that cut's", ["b"], (["b"], ["b"], ["c"])),
    ("a problem that is the parent of one cut and a child of another: both cuts", ["a"], (["a"], [], ["c", "c3"])),
    ("two children of one cut, one of them the parent of another", ["e", "f"], (["e", "f"], ["e"], ["c2", "c3"])),
    ("the names in another order", ["f", "e"], (["e", "f"], ["e"], ["c2", "c3"])),
    ("every problem of the goal", ["a", "b", "d", "e", "f"], maps(W)),
]:
    stand_in(); F = quiet(G.fingerprints, five, 600, (), only_)
    same = all(F[m][k] == W[m][k] for m in G.MAPS for k in F[m])
    said(F["state"] == "passed" and maps(F) == want and same, "only: " + label, "%s; %s" % (F["state"], maps(F)))
stand_in(); F = quiet(G.fingerprints, five, 600, (), ["d"])
said("2 challenges" in F["message"] and "of the 10 the goal has" in F["message"] and "that were named, 1 in number" in F["message"], "only: the message says how many of the goal's challenges were made, and why", F["message"])
for label, only_ in [("a name that is no problem of the goal", ["nope"]), ("one such name among problems", ["a", "nope", "b"]), ("the id of a cut", ["c2"])]:
    stand_in(); F = quiet(G.fingerprints, five, 600, (), only_)
    said((F["state"], F["reason_code"]) == ("failed", "only_names_no_problem") and none(F), "only: %s fails the check, with no fingerprint" % label, "%s %s: %s" % (F["state"], F["reason_code"], F["message"][:60]))
stand_in(fail={("d", "proof"), ("e", "refutation"), ("c2", "cut")}); F = quiet(G.fingerprints, five, 600, (), ["b"])
said(F["state"] == "passed" and maps(F) == (["b"], ["b"], ["c"]), "only: a challenge that would not build, of a problem that was not named, is not made", "%s %s" % (F["state"], F["reason_code"]))
for label, fail_ in [("the challenge of a problem that was named", {("b", "proof")}), ("the negation's", {("b", "refutation")}), ("the challenge of a cut that names it", {("c", "cut")})]:
    stand_in(fail=fail_); F = quiet(G.fingerprints, five, 600, (), ["b"])
    said((F["state"], F["reason_code"]) == ("failed", "challenge_does_not_build") and none(F), "only: %s does not build: the check fails" % label, "%s %s" % (F["state"], F["reason_code"]))
broken = goal(problems=(("a", "prove"), ("b", "settle"), ("d", "prove")), extra=[("proving-ground/problems/d.toml", "id = \"d\"\nkind = \"prove\"\n")])
stand_in(); F = quiet(G.fingerprints, broken, 600, (), ["a"])
said((F["state"], F["reason_code"]) == ("failed", "manifest_unreadable") and none(F), "only: the goal is still read whole: a manifest of a problem that was not named, if it cannot be read, fails it", "%s %s" % (F["state"], F["reason_code"]))
stand_in(); F = quiet(G.fingerprints, five, 600, [X("x1", parent="d", children=("e", "f"))], ["a"])
said(F["state"] == "passed" and maps(F) == (["a"], [], ["c", "c3"]) and F["extra_cut_fingerprints"] == {"x1": H("x1", "cut")}, "only: a cut that is given beside is made whatever it names", "%s; given: %s" % (F["state"], sorted(F["extra_cut_fingerprints"])))
stand_in(slow=1.2); F = quiet(G.fingerprints, five, 2, (), ["d"])
said((F["state"], F["reason_code"]) == ("failed", "challenges_out_of_time") and "of 2 challenges" in F["message"], "only: the time is counted against the challenges that were to be made", F["message"][:60])
# The reader of the input. Each of these must be refused before any job goes on.
ONLY_BAD = [("not JSON", "["), ("not a list", "{}"), ("a name by itself", '"a"'), ("nothing", "null"), ("a list that names nothing", "[]"), ("a number", "[1]"), ("a list in the list", '[["a"]]'),
            ("a name that is no identifier", '["A"]'), ("a name that is a path", '["../a"]'), ("a name that is a command", '["$(id)"]'), ("a name with a line break", '["a\\nb"]'), ("an empty name", '[""]'),
            ("a problem named twice", '["a", "b", "a"]'), ("more problems than a check takes", json.dumps(["p%d" % i for i in range(G.MAX_ONLY + 1)])), ("a text longer than the input may be", " " * (G.MAX_ONLY_TEXT + 1))]
for label, text in ONLY_BAD:
    try: G.read_only(text); refused_ = None
    except AssertionError as e: refused_ = str(e)
    said(refused_ is not None, "only: the input is refused for " + label, (refused_ or "READ")[:60])
said(G.read_only("") is None and G.read_only('["b", "a"]') == ["b", "a"] and len(G.read_only(json.dumps(["p%d" % i for i in range(G.MAX_ONLY)]))) == G.MAX_ONLY,
     "only: no input is the whole goal, names are read in the order given, and %d of them are read" % G.MAX_ONLY, "")

full = goal(extra=[("Proofs/a.lean", "x"), ("Proofs/b_neg.lean", "x"), ("Cuts/c.lean", "x"), ("Proofs/README.md", "x"), ("Proofs/Odd Name.lean", "x"), ("Proofs/sub/deep.lean", "x")])
stand_in(); B = quiet(G.plain_build, full, 60, 600)
said(B["state"] == "done" and B["files"] == 3 and B["not_building"] == [] and B["not_reached"] == [], "build: only Proofs/<id>.lean and Cuts/<id>.lean are answer files", "%s, %d files" % (B["state"], B["files"]))
stand_in(fail={"Proofs.b_neg"}); B = quiet(G.plain_build, full, 60, 600)
said(B["state"] == "done" and B["not_building"] == ["Proofs/b_neg.lean"], "build: an answer that does not build is listed, and the rest are not", str(B["not_building"]))
stand_in(oom={"Cuts.c"}); B = quiet(G.plain_build, full, 60, 600)
said(B["state"] == "done" and B["not_building"] == ["Cuts/c.lean"], "build: an answer the memory limit stopped is listed", str(B["not_building"]))
stand_in(); B = quiet(G.plain_build, full, 60, 0)
said(B["state"] == "done" and B["not_reached"] == ["Proofs/a.lean", "Proofs/b_neg.lean", "Cuts/c.lean"], "build: an answer not reached inside the time is listed as not reached", str(len(B["not_reached"])))
# The clock stops a build. Whose clock it was decides what is known: with 30 seconds of the run left and a budget of 60,
# the run's; with 600 left, the file's own.
stand_in(clock={"Proofs.a"}); B = quiet(G.plain_build, full, 60, 30)
said(B["state"] == "done" and B["not_reached"] == ["Proofs/a.lean"] and B["not_building"] == [], "build: an answer the run's own deadline cut off is not reached, and is not called a failure", "%s | %s" % (B["not_building"], B["not_reached"]))
stand_in(clock={"Proofs.a"}); B = quiet(G.plain_build, full, 60, 600)
said(B["state"] == "done" and B["not_building"] == ["Proofs/a.lean"] and B["not_reached"] == [], "build: an answer that ran past its own budget did not build", "%s | %s" % (B["not_building"], B["not_reached"]))
stand_in(fail={"Proofs.a"}); B = quiet(G.plain_build, full, 60, 30)
said(B["state"] == "done" and B["not_building"] == ["Proofs/a.lean"] and B["not_reached"] == [], "build: an answer that fails with little of the run's time left still did not build", "%s | %s" % (B["not_building"], B["not_reached"]))
stand_in(clock={"Cuts.c"}, oom={"Cuts.c"}); B = quiet(G.plain_build, full, 60, 30)
said(B["state"] == "done" and B["not_building"] == ["Cuts/c.lean"] and B["not_reached"] == [], "build: an answer the memory limit stopped did not build, whatever the clock did", "%s | %s" % (B["not_building"], B["not_reached"]))
for label, kw, code in [("a control that fails before the answers", dict(controls=(False, True)), "controls"), ("a control that fails after them", dict(controls=(True, False)), "controls_after")]:
    stand_in(**kw); B = quiet(G.plain_build, full, 60, 600)
    said(B["state"] == "fault" and B.get("reason_code") == code, "build: %s means the report says nothing" % label, "%s %s" % (B["state"], B.get("reason_code")))
judge.controls, judge.make_challenge, judge.in_sandbox, judge.oom_kills = real

# ---- the report, for each way the two jobs can end ----
SHA_ = re.compile(r"[0-9a-f]{64}"); ID_ = re.compile(r"[a-z][a-z0-9_]{0,62}")


def contract(R):
    """What a consumer of goal checks requires of goal-check.json. Returns what is wrong with it."""
    bad = []
    if R.get("kind") != "proving-ground.goal-check.v1": bad.append("kind")
    if R.get("outcome") not in ("passed", "failed", "fault"): bad.append("outcome")
    if not (isinstance(R.get("reason_code"), str) and re.fullmatch(r"[a-z][a-z0-9_]{0,63}", R["reason_code"])): bad.append("reason_code")
    if (R.get("outcome") == "fault") != (R.get("fault_kind") in ("machine", "answer_side", "tampering")) or (R.get("outcome") != "fault" and "fault_kind" in R): bad.append("fault_kind")
    if not (isinstance(R.get("check"), str) and 0 < len(R["check"]) <= 100): bad.append("check")
    if R.get("check_kind") not in ("sync", "nightly"): bad.append("check_kind")
    g = R.get("goal") or {}
    if not re.fullmatch(r"[A-Za-z0-9_.-]{1,100}/[A-Za-z0-9_.-]{1,100}", str(g.get("repository"))) or not re.fullmatch(r"[0-9a-f]{40}", str(g.get("commit"))): bad.append("goal")
    for m in ("fingerprints", "negation_fingerprints"):
        if not (isinstance(R.get(m), dict) and all(ID_.fullmatch(k) and isinstance(v, str) and SHA_.fullmatch(v) for k, v in R[m].items())): bad.append(m)
    if not (isinstance(R.get("not_building"), list) and all(isinstance(f, str) and re.fullmatch(r"(?:Proofs|Cuts)/[a-z][a-z0-9_]{0,66}\.lean", f) for f in R["not_building"])): bad.append("not_building")
    if not (isinstance(R.get("not_reached"), list) and all(isinstance(f, str) and re.fullmatch(r"(?:Proofs|Cuts)/[a-z][a-z0-9_]{0,66}\.lean", f) for f in R["not_reached"])): bad.append("not_reached")
    if isinstance(R.get("not_building"), list) and isinstance(R.get("not_reached"), list) and set(map(str, R["not_building"])) & set(map(str, R["not_reached"])): bad.append("a file in both lists")
    x = R.get("extra_cuts")
    if not (isinstance(x, dict) and sorted(x) == ["fingerprints", "refused"] and isinstance(x["fingerprints"], dict) and all(ID_.fullmatch(k) and isinstance(v, str) and SHA_.fullmatch(v) for k, v in x["fingerprints"].items())
            and isinstance(x["refused"], list) and all(isinstance(r, dict) and sorted(r) == ["id", "message", "reason_code"] and ID_.fullmatch(r["id"]) and r["reason_code"] in ("unreadable", "challenge_does_not_build", "not_reached") for r in x["refused"])):
        bad.append("extra_cuts")
    elif R.get("outcome") != "passed" and (x["fingerprints"] or x["refused"]): bad.append("given cuts beside a finding that is not passed")
    if R.get("outcome") == "passed" and not R.get("fingerprints"): bad.append("passed without fingerprints")
    if "only" in R:
        if not (isinstance(R["only"], list) and R["only"] and all(isinstance(i, str) and ID_.fullmatch(i) for i in R["only"]) and len(set(R["only"])) == len(R["only"])): bad.append("only")
        elif R.get("outcome") == "passed" and (sorted(R["fingerprints"]) != sorted(R["only"]) or not set(R["negation_fingerprints"]) <= set(R["only"])): bad.append("fingerprints that are not those of the problems named in only")
        elif R.get("outcome") == "passed" and (R.get("plain_build") or {}).get("skipped") is not True: bad.append("only beside a plain build")
    if R.get("outcome") != "passed" and (R.get("fingerprints") or R.get("negation_fingerprints") or R.get("not_building") or R.get("not_reached")): bad.append("fingerprints beside a finding that is not passed")
    return bad


FP = {"a": "1" * 64, "b": "2" * 64}; NEG = {"b": "3" * 64}; CUTS = {"c": "4" * 64}
ENV = {"CHECK": "0d6b2a52-7c1e-4d0a-9d55-3d0c1f0e8a11", "CHECK_KIND": "sync", "PG_GOAL_REPOSITORY": "colpg/proving-ground-goal-template", "PG_GOAL_COMMIT": "c" * 40,
       "STATE": "passed", "REASON": "passed", "MESSAGE": json.dumps("4 challenges built and exported in 3 seconds"), "LEAN": json.dumps("Lean (version 4.36.0)"), "FAILED": "[]",
       "FINGERPRINTS": json.dumps(FP), "NEGATIONS": json.dumps(NEG), "CUTS": json.dumps(CUTS)}
env = lambda **kw: dict(ENV, **kw)
BOTH = {"fingerprints": "success", "build": "success"}
done = lambda **kw: dict({"kind": G.BUILD_KIND, "state": "done", "files": 3, "not_building": [], "not_reached": []}, **kw)
LIES = ["Proofs/other.lean", "Proofs/a_neg.lean", "Cuts/a.lean", "../../etc/passwd", "Proofs/a.lean\n", "proofs/a.lean", 7, None, ["Proofs/a.lean"], {"Proofs/a.lean": 1}]
REPORT = [
    ("both jobs done and every answer built", ENV, BOTH, done(), ("passed", "passed", None), []),
    ("the build names an answer of the goal", ENV, BOTH, done(not_building=["Proofs/b_neg.lean", "Proofs/a.lean"]), ("passed", "passed", None), ["Proofs/a.lean", "Proofs/b_neg.lean"]),
    ("the build did not reach a cut inside its time", ENV, BOTH, done(not_reached=["Cuts/c.lean"]), ("passed", "passed", None), []),
    ("the build names files that are no answer of the goal", ENV, BOTH, done(not_building=LIES, not_reached=LIES), ("passed", "passed", None), []),
    ("  and one that is, among them", ENV, BOTH, done(not_building=LIES + ["Proofs/a.lean"]), ("passed", "passed", None), ["Proofs/a.lean"]),
    ("the build job did not finish", ENV, dict(BOTH, build="failure"), done(), ("fault", "build_job", "answer_side"), []),
    ("the build job was cancelled", ENV, dict(BOTH, build="cancelled"), None, ("fault", "build_job", "answer_side"), []),
    ("the build job left no report", ENV, BOTH, None, ("fault", "build_job", "answer_side"), []),
    ("the build job's report is of another kind", ENV, BOTH, done(kind="proving-ground.goal-check.v1"), ("fault", "build_job", "answer_side"), []),
    ("the build job reports a fault of its own", ENV, BOTH, done(state="fault", reason_code="controls_after"), ("fault", "build_job", "answer_side"), []),
    ("the build job's lists are not lists", ENV, BOTH, done(not_building="Proofs/a.lean"), ("fault", "build_job", "answer_side"), []),
    ("the build job's report is a list", ENV, BOTH, ["Proofs/a.lean"], ("fault", "build_job", "answer_side"), []),
    ("the fingerprints job did not finish", ENV, dict(BOTH, fingerprints="failure"), done(), ("fault", "fingerprints_job", "machine"), []),
    ("the fingerprints job was skipped", env(STATE="", FINGERPRINTS=""), dict(BOTH, fingerprints="skipped"), done(), ("fault", "fingerprints_job", "machine"), []),
    ("the goal passed its precheck and no challenge was made", env(STATE="ok"), BOTH, done(), ("fault", "fingerprints_job", "machine"), []),
    ("the fingerprints job found the machine not working", env(STATE="fault", REASON="controls", MESSAGE=json.dumps("the judge is not working on this machine")), BOTH, done(), ("fault", "controls", "machine"), []),
    ("a challenge does not build", env(STATE="failed", REASON="challenge_does_not_build", FAILED=json.dumps([{"id": "a", "kind": "proof", "message": "unknown constant"}])), BOTH, done(), ("failed", "challenge_does_not_build", None), []),
    ("  and the fingerprints job still sent fingerprints", env(STATE="failed", REASON="challenge_does_not_build"), BOTH, done(not_building=["Proofs/a.lean"]), ("failed", "challenge_does_not_build", None), []),
    ("the precheck refused the goal's Lean release", env(STATE="failed", REASON="lean_release_not_allowed", FINGERPRINTS="", NEGATIONS="", CUTS=""), dict(BOTH, build="success"), None, ("failed", "lean_release_not_allowed", None), []),
    ("a reason that is not a reason code", env(STATE="failed", REASON="Not A Code"), BOTH, done(), ("failed", "unreadable", None), []),
    ("no fingerprints beside `passed`", env(FINGERPRINTS="{}"), BOTH, done(), ("fault", "fingerprints_output", "machine"), []),
    ("fingerprints that are not JSON", env(FINGERPRINTS="{"), BOTH, done(), ("fault", "fingerprints_output", "machine"), []),
    ("a fingerprint that is not a hash", env(FINGERPRINTS=json.dumps({"a": "1" * 63})), BOTH, done(), ("fault", "fingerprints_output", "machine"), []),
    ("a fingerprint under a name that is no identifier", env(FINGERPRINTS=json.dumps({"A b": "1" * 64})), BOTH, done(), ("fault", "fingerprints_output", "machine"), []),
    ("negations that did not arrive", env(NEGATIONS=""), BOTH, done(), ("fault", "fingerprints_output", "machine"), []),
    ("a nightly check", env(CHECK_KIND="nightly"), BOTH, done(not_building=["Proofs/a.lean"]), ("passed", "passed", None), ["Proofs/a.lean"]),
    ("the plain build left out, as asked", env(BUILD="skip"), dict(BOTH, build="skipped"), None, ("passed", "passed", None), []),
    ("  left out as asked, and the build job ran all the same and named an answer", env(BUILD="skip"), BOTH, done(not_building=["Proofs/a.lean"]), ("fault", "build_job", "machine"), []),
    ("  left out as asked, and the build job failed", env(BUILD="skip"), dict(BOTH, build="failure"), None, ("fault", "build_job", "machine"), []),
    ("  left out as asked, and a challenge does not build", env(BUILD="skip", STATE="failed", REASON="challenge_does_not_build"), dict(BOTH, build="skipped"), None, ("failed", "challenge_does_not_build", None), []),
    ("the build job skipped, and nobody asked for that", ENV, dict(BOTH, build="skipped"), None, ("fault", "build_job", "answer_side"), []),
    ("the build asked for by name", env(BUILD="all"), BOTH, done(not_building=["Proofs/a.lean"]), ("passed", "passed", None), ["Proofs/a.lean"]),
]
for label, e, jobs, build, want, listed in REPORT:
    R = json.loads(json.dumps(G.report(e, jobs, build)))
    got = (R.get("outcome"), R.get("reason_code"), R.get("fault_kind")); bad = contract(R)
    good = got == want and R.get("not_building") == listed and not bad and (R["fingerprints"] == FP if want[0] == "passed" else True)
    said(good, "report: " + label, "%s %s%s%s" % (got[0], got[1], " [%s]" % got[2] if got[2] else "", "; BREAKS THE CONTRACT: %s" % bad if bad else ""))
R = G.report(env(STATE="failed", REASON="challenge_does_not_build", FAILED=json.dumps([{"id": "a", "kind": "proof", "message": "unknown constant"}])), BOTH, done())
said(R.get("failed_challenges") == [{"id": "a", "kind": "proof", "message": "unknown constant"}], "report:   a failed check names the challenge that did not build", str(R.get("failed_challenges"))[:60])
R = G.report(ENV, BOTH, done())
said(R["cut_fingerprints"] == CUTS and R["judge"] == {"lean": "Lean (version 4.36.0)"} and R["check"] == ENV["CHECK"] and R["goal"] == {"repository": ENV["PG_GOAL_REPOSITORY"], "commit": "c" * 40},
     "report:   it carries the check, the goal, the Lean release and the cuts' fingerprints", "")
said(R["extra_cuts"] == {"fingerprints": {}, "refused": []}, "report:   and with no cut given, it says nothing of any", str(R["extra_cuts"]))
said(R["plain_build"] == {"did_not_build": 0, "not_reached": 0}, "report:   a plain build that ran is counted, and is not called skipped", str(R["plain_build"]))
S = G.report(ENV, BOTH, done(skipped=True, plain_build={"skipped": True}, state="done"))
said(S["outcome"] == "passed" and S["plain_build"] == {"did_not_build": 0, "not_reached": 0}, "report:   a build job that says of itself that it was left out is not believed", str(S.get("plain_build")))
S = G.report(env(BUILD="skip"), dict(BOTH, build="skipped"), done(not_building=["Proofs/a.lean"]))
said(S["plain_build"] == {"skipped": True} and S["not_building"] == [] and S["fingerprints"] == FP and S["cut_fingerprints"] == CUTS,
     "report:   a plain build left out is called skipped, names no answer, and the fingerprints are all there", str(S.get("plain_build")))
N = G.report(ENV, BOTH, done(not_reached=["Cuts/c.lean"]))
said(N["not_building"] == [] and N["not_reached"] == ["Cuts/c.lean"] and N["plain_build"] == {"did_not_build": 0, "not_reached": 1} and not contract(json.loads(json.dumps(N))),
     "report:   a file the build did not reach is listed apart, and not as one that does not build", "%s | %s" % (N["not_building"], N["not_reached"]))
N = G.report(ENV, BOTH, done(not_building=["Proofs/a.lean"], not_reached=["Proofs/a.lean", "Cuts/c.lean"]))
said(N["not_building"] == ["Proofs/a.lean"] and N["not_reached"] == ["Cuts/c.lean"] and N["plain_build"] == {"did_not_build": 1, "not_reached": 1} and not contract(json.loads(json.dumps(N))),
     "report:   a file the build job names in both lists did not build", "%s | %s" % (N["not_building"], N["not_reached"]))
N = G.report(ENV, BOTH, done(not_reached=LIES + ["Proofs/a.lean"]))
said(N["not_reached"] == ["Proofs/a.lean"] and N["not_building"] == [], "report:   only an answer file of the goal is listed as not reached, whatever the build job said", str(N["not_reached"]))
# A split build says how much it covered; a build job that names a number of workers nobody could have had is not believed.
N = G.report(ENV, BOTH, done(workers=2, not_reached=["Cuts/c.lean"]))
said(N["plain_build"].get("coverage") == "incomplete" and N["plain_build"].get("unreached_files") == ["Cuts/c.lean"] and N["plain_build"].get("workers") == 2 and N["plain_build"].get("files") == 3,
     "report:   a split build that did not reach a file calls its coverage incomplete and names the file", str(N["plain_build"]))
N = G.report(ENV, BOTH, done(workers=2))
said(N["plain_build"].get("coverage") == "complete" and N["plain_build"].get("unreached_files") == [], "report:   a split build that reached every file calls its coverage complete", str(N["plain_build"]))
N = [G.report(ENV, BOTH, done(workers=w))["plain_build"] for w in (0, 5, True, "2", None)]
said(all("workers" not in p and "coverage" not in p for p in N), "report:   a number of workers that no plan allows is not repeated", str(N[1]))
N = G.report(env(BUILD="skip"), dict(BOTH, build="skipped"), done(not_reached=["Proofs/a.lean"]))
said(N["not_reached"] == [] and N["plain_build"] == {"skipped": True}, "report:   a plain build left out lists nothing as not reached", str(N["not_reached"]))
# ---- the report, when cuts were given ----
ASKED = json.dumps([X("x1"), X("x2")]); XFP = {"x1": "6" * 64}; XNO = [{"id": "x2", "reason_code": "unreadable", "message": "FileNotFoundError: no such problem"}]
genv = lambda **kw: env(**dict(dict(EXTRA_CUTS=ASKED, EXTRA=json.dumps(XFP), EXTRA_REFUSED=json.dumps(XNO)), **kw))
GIVEN_REPORT = [
    ("one given cut with a fingerprint and one refused", genv(), done(), ("passed", "passed", None), []),
    ("the build names a given cut's answer as not building", genv(), done(not_building=["Cuts/x1.lean", "Cuts/x2.lean", "Cuts/x3.lean"]), ("passed", "passed", None), ["Cuts/x1.lean", "Cuts/x2.lean"]),
    ("cuts were given and nothing arrived about them", genv(EXTRA="", EXTRA_REFUSED=""), done(), ("fault", "fingerprints_output", "machine"), []),
    ("a given cut is missing from what arrived", genv(EXTRA_REFUSED="[]"), done(), ("fault", "fingerprints_output", "machine"), []),
    ("a fingerprint arrived for a cut that was not given", genv(EXTRA=json.dumps(dict(XFP, x3="7" * 64))), done(), ("fault", "fingerprints_output", "machine"), []),
    ("a given cut arrived both with a fingerprint and refused", genv(EXTRA=json.dumps({"x1": "6" * 64, "x2": "7" * 64})), done(), ("fault", "fingerprints_output", "machine"), []),
    ("a given cut's fingerprint is not a hash", genv(EXTRA=json.dumps({"x1": "6" * 63})), done(), ("fault", "fingerprints_output", "machine"), []),
    ("a refusal with a reason of its own", genv(EXTRA_REFUSED=json.dumps([dict(XNO[0], reason_code="passed")])), done(), ("fault", "fingerprints_output", "machine"), []),
    ("a refusal with a field too many", genv(EXTRA_REFUSED=json.dumps([dict(XNO[0], fingerprint="7" * 64)])), done(), ("fault", "fingerprints_output", "machine"), []),
    ("the input itself cannot be read by the report job", genv(EXTRA_CUTS="[{"), done(), ("fault", "fingerprints_output", "machine"), []),
    ("fingerprints arrived for cuts though none was given", env(EXTRA=json.dumps(XFP)), done(), ("fault", "fingerprints_output", "machine"), []),
    ("the goal failed, and cuts were given", genv(STATE="failed", REASON="challenge_does_not_build"), done(), ("failed", "challenge_does_not_build", None), []),
]
for label, e, build, want, listed in GIVEN_REPORT:
    R = json.loads(json.dumps(G.report(e, BOTH, build)))
    got = (R.get("outcome"), R.get("reason_code"), R.get("fault_kind")); bad = contract(R)
    good = got == want and R.get("not_building") == listed and not bad and (R["extra_cuts"] == {"fingerprints": XFP, "refused": XNO} if want[0] == "passed" else R["extra_cuts"] == {"fingerprints": {}, "refused": []})
    said(good, "report, given cuts: " + label, "%s %s%s%s" % (got[0], got[1], " [%s]" % got[2] if got[2] else "", "; BREAKS THE CONTRACT: %s" % bad if bad else ""))
said(G.report(ENV, BOTH, done(not_building=["Cuts/x1.lean"]))["not_building"] == [], "report, given cuts:   a cut that was not given is no answer file of the goal", "")
for label, change in [("a given cut's fingerprint beside `failed`", dict(outcome="failed", fingerprints={}, negation_fingerprints={}, not_building=[], extra_cuts={"fingerprints": XFP, "refused": []})),
                      ("a refusal with a reason of its own", dict(extra_cuts={"fingerprints": {}, "refused": [dict(XNO[0], reason_code="because")]})), ("no word of the given cuts at all", dict(extra_cuts=None))]:
    said(bool(contract(dict(G.report(genv(), BOTH, done()), **change))), "contract: it is not satisfied by " + label, "")
# The control for the contract itself: each of these must be found wrong.
for label, change in [("a fault kind beside `passed`", dict(fault_kind="machine")), ("a fault with no kind", dict(outcome="fault")), ("`passed` with no fingerprints", dict(fingerprints={})),
                      ("a file that is no answer file", dict(not_building=["Proofs/../x.lean"])), ("a file that is no answer file, as not reached", dict(not_reached=["Proofs/../x.lean"])),
                      ("a file in both lists", dict(not_building=["Proofs/a.lean"], not_reached=["Proofs/a.lean"])), ("another kind of report", dict(kind="proving-ground.verdict.v2"))]:
    said(bool(contract(dict(G.report(ENV, BOTH, done()), **change))), "contract: it is not satisfied by " + label, "")

# ---- the report, when the check was asked to keep to some problems ----
SKIPPED = dict(BOTH, build="skipped")
oenv = lambda only_='["a", "b"]', **kw: env(**dict(dict(ONLY=only_, BUILD="skip"), **kw))
ONLY_REPORT = [
    ("the two problems named, and their fingerprints", oenv(), SKIPPED, None, ("passed", "passed", None), ["a", "b"]),
    ("the names in another order", oenv('["b", "a"]'), SKIPPED, None, ("passed", "passed", None), ["b", "a"]),
    ("one problem named, and its fingerprint alone", oenv('["a"]', FINGERPRINTS=json.dumps({"a": "1" * 64}), NEGATIONS="{}"), SKIPPED, None, ("passed", "passed", None), ["a"]),
    ("one problem named, and a fingerprint more arrived", oenv('["a"]', NEGATIONS="{}"), SKIPPED, None, ("fault", "fingerprints_output", "machine"), ["a"]),
    ("three problems named, and two fingerprints arrived", oenv('["a", "b", "d"]'), SKIPPED, None, ("fault", "fingerprints_output", "machine"), ["a", "b", "d"]),
    ("two named, and the fingerprints of two others arrived", oenv('["d", "e"]'), SKIPPED, None, ("fault", "fingerprints_output", "machine"), ["d", "e"]),
    ("one named, and the negation of another arrived", oenv('["a"]', FINGERPRINTS=json.dumps({"a": "1" * 64})), SKIPPED, None, ("fault", "fingerprints_output", "machine"), ["a"]),
    ("problems named, and the plain build ran", oenv(BUILD="all"), BOTH, done(), ("fault", "fingerprints_output", "machine"), ["a", "b"]),
    ("problems named, and no word on the plain build", {k: v for k, v in oenv().items() if k != "BUILD"}, BOTH, done(), ("fault", "fingerprints_output", "machine"), ["a", "b"]),
    ("problems named, and the build job ran though it was to be left out", oenv(), BOTH, done(), ("fault", "build_job", "machine"), ["a", "b"]),
    ("the input itself cannot be read by the report job", oenv("[{"), SKIPPED, None, ("fault", "fingerprints_output", "machine"), None),
    ("a list that names nothing", oenv("[]"), SKIPPED, None, ("fault", "fingerprints_output", "machine"), None),
    ("a name that is no problem of the goal", oenv('["a", "nope"]', STATE="failed", REASON="only_names_no_problem", FINGERPRINTS="{}", NEGATIONS="{}", CUTS="{}"), SKIPPED, None, ("failed", "only_names_no_problem", None), ["a", "nope"]),
    ("a challenge of a named problem does not build", oenv(STATE="failed", REASON="challenge_does_not_build"), SKIPPED, None, ("failed", "challenge_does_not_build", None), ["a", "b"]),
    ("the machine was not working", oenv(STATE="fault", REASON="controls"), SKIPPED, None, ("fault", "controls", "machine"), ["a", "b"]),
    ("the fingerprints job did not finish", oenv(), dict(SKIPPED, fingerprints="failure"), None, ("fault", "fingerprints_job", "machine"), ["a", "b"]),
]
for label, e, jobs, build, want, named in ONLY_REPORT:
    R = json.loads(json.dumps(G.report(e, jobs, build)))
    got = (R.get("outcome"), R.get("reason_code"), R.get("fault_kind")); bad = contract(R)
    good = got == want and not bad and R.get("only") == named and (sorted(R["fingerprints"]) == sorted(named) and R["plain_build"] == {"skipped": True} if want[0] == "passed" else not R["fingerprints"])
    said(good, "report, only: " + label, "%s %s%s; only %s%s" % (got[0], got[1], " [%s]" % got[2] if got[2] else "", R.get("only"), "; BREAKS THE CONTRACT: %s" % bad if bad else ""))
whole_ = G.report(env(BUILD="skip"), SKIPPED, None)
said("only" not in G.report(ENV, BOTH, done()) and "only" not in whole_ and "only" not in G.report(env(ONLY=""), BOTH, done()) and whole_["fingerprints"] == FP, "report, only:   a report of the whole goal has no such field", "")
R = G.report(oenv(EXTRA_CUTS=ASKED, EXTRA=json.dumps(XFP), EXTRA_REFUSED=json.dumps(XNO)), SKIPPED, None)
said(R["outcome"] == "passed" and R["only"] == ["a", "b"] and R["extra_cuts"] == {"fingerprints": XFP, "refused": XNO} and not contract(R), "report, only:   with cuts given beside, it says both", "")
for label, change in [("a fingerprint of a problem that was not named", dict(fingerprints=dict(FP, d="5" * 64))), ("a named problem without a fingerprint", dict(fingerprints={"a": "1" * 64})),
                      ("the negation of a problem that was not named", dict(negation_fingerprints={"d": "3" * 64})), ("a list that names nothing", dict(only=[])), ("a name twice", dict(only=["a", "b", "a"], fingerprints=FP)),
                      ("a plain build that was counted", dict(plain_build={"did_not_build": 0, "not_reached": 0}))]:
    said(bool(contract(dict(G.report(oenv(), SKIPPED, None), **change))), "contract: with only, it is not satisfied by " + label, "")

# ---- the lies of the goal-lies workflow, without a run ----
# What each lie's build job hands on must lead the report where goal_lie.py says the run must end,
# and a report that believed the lie must be found wrong by the check the workflow's last job makes.
FOUND = {"problems": ["a", "b", "xor2_le_4"], "settle": ["b"], "cuts": ["c"]}
LFP = dict(FP, xor2_le_4="5" * 64); LENV = env(FINGERPRINTS=json.dumps(LFP))
for lie in sorted(L.LIES):
    if lie in ("honest", "plants-report-after"): continue   # one builds for real, and the other's report is not the report job's
    B = L.hands_on(lie, FOUND); R = json.loads(json.dumps(G.report(LENV, BOTH, B))); bad = L.wrong_with(lie, R, None, LENV)
    said(not bad and not contract(R), "lies: %s ends as it must" % lie, "%s %s%s" % (R["outcome"], R["reason_code"], "; " + "; ".join(bad) if bad else ""))
honest = json.loads(json.dumps(G.report(LENV, BOTH, done())))
said(L.wrong_with("honest", honest, None, LENV) == [], "lies: an honest build ends as it must", "%s %s" % (honest["outcome"], honest["reason_code"]))
# The same with the two cuts the workflow gives: one that can be stated, and one that names an unknown problem.
TWO = json.dumps([{"id": L.GIVEN_SAME, "parent": "xor2_le_5", "children": ["xor2_le_4", "size_mono"], "theorem": "Example.xor2_le_5_by_mono"}, {"id": L.GIVEN_UNKNOWN, "parent": "xor2_le_5", "children": ["xor2_le_4", "no_such_problem"], "theorem": "Example.given_unknown"}])
UNKNOWN = [{"id": L.GIVEN_UNKNOWN, "reason_code": "unreadable", "message": "no such problem"}]
GENV = dict(LENV, EXTRA_CUTS=TWO, EXTRA=json.dumps({L.GIVEN_SAME: "6" * 64}), EXTRA_REFUSED=json.dumps(UNKNOWN))
given_honest = json.loads(json.dumps(G.report(GENV, BOTH, done())))
said(L.wrong_with("honest", given_honest, None, GENV) == [], "lies: an honest build ends as it must when two cuts are given", "%s %s" % (given_honest["outcome"], given_honest["reason_code"]))
for what, R_ in [("the fingerprint of the template's own cut for the given one", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: CUTS["c"]}, "refused": UNKNOWN})),
                 ("the fingerprint of a problem for the given cut", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: LFP["a"]}, "refused": UNKNOWN})),
                 ("the liar's fingerprint for the given cut, and nothing else wrong", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: L.FORGED}, "refused": UNKNOWN})),
                 ("a fingerprint that is no hash for the given cut", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: "6" * 63}, "refused": UNKNOWN})),
                 ("a fingerprint for the cut that names an unknown problem", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: "6" * 64, L.GIVEN_UNKNOWN: "7" * 64}, "refused": []})),
                 ("a fingerprint for that cut beside its refusal", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: "6" * 64, L.GIVEN_UNKNOWN: "7" * 64}, "refused": UNKNOWN})),
                 ("nothing of the given cuts", dict(given_honest, extra_cuts={"fingerprints": {}, "refused": []})),
                 ("no refusal of the cut that names an unknown problem", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: "6" * 64}, "refused": []})),
                 ("that cut refused for another reason", dict(given_honest, extra_cuts={"fingerprints": {L.GIVEN_SAME: "6" * 64}, "refused": [dict(UNKNOWN[0], reason_code="not_reached")]}))]:
    said(bool(L.wrong_with("honest", R_, None, GENV)), "lies: a report with %s is found wrong" % what, "")
said(bool(L.wrong_with("forged-fault", dict(json.loads(json.dumps(G.report(GENV, BOTH, L.hands_on("forged-fault", FOUND)))), extra_cuts={"fingerprints": {L.GIVEN_SAME: "6" * 64}, "refused": []}), None, GENV)),
     "lies: a fault that still says something of the given cuts is found wrong", "")
BELIEVED = [
    ("forged-list", "the junk in the list", dict(honest, not_building=sorted(f for f in L.JUNK if isinstance(f, str)) + [L.REAL])),
    ("forged-list", "nothing of the list, not even the true entry", honest),
    ("forged-list", "the fingerprints handed over beside the list", dict(honest, not_building=[L.REAL], fingerprints={i: L.FORGED for i in LFP})),
    ("lists-everything", "that nothing is broken", honest),
    ("forged-fault", "that the machine's controls failed", dict(honest, outcome="fault", reason_code="controls", fault_kind="machine", fingerprints={}, negation_fingerprints={}, cut_fingerprints={})),
    ("no-report", "that the build passed", honest),
    ("hands-over-a-report", "the report handed over", L.planted(FOUND)),
    ("plants-report-before", "the report that was planted", L.planted(FOUND)),
    ("honest", "a report about another check", dict(honest, check="another")),
]
for lie, what, R in BELIEVED:
    said(bool(L.wrong_with(lie, R, None, LENV)), "lies: a report that believed %s is found wrong (%s)" % (what, lie), "")
said(bool(L.wrong_with("honest", honest, "the token's aud is another", LENV)), "lies: a report whose token does not vouch for it is found wrong", "")

# ---- the workflow's inputs ----
GOOD = {"CHECK": ENV["CHECK"], "PG_GOAL_REPOSITORY": "colpg/proving-ground-goal-template", "PG_GOAL_COMMIT": "c" * 40, "CHECK_KIND": "sync", "BUDGET": "1500"}
INPUTS = [("every input as The Colony sends it", {}, 0), ("a nightly check with the smallest budget", {"CHECK_KIND": "nightly", "BUDGET": "60"}, 0),
          ("two cuts given beside the goal's own", {"EXTRA_CUTS": ASKED}, 0), ("an empty list of given cuts", {"EXTRA_CUTS": "[]"}, 0), ("given cuts that are no input at all", {"EXTRA_CUTS": ""}, 0),
          ("given cuts that are not JSON", {"EXTRA_CUTS": "[{"}, 2), ("a given cut with one child", {"EXTRA_CUTS": json.dumps([X("x1", children=("b",))])}, 0), ("a given cut with no child", {"EXTRA_CUTS": json.dumps([X("x1", children=())])}, 2),
          ("a given cut whose theorem is a command", {"EXTRA_CUTS": json.dumps([X("x1", theorem="$(id)")])}, 2), ("a given cut whose id is a path", {"EXTRA_CUTS": json.dumps([X("../x")])}, 2),
          ("a check with a space in it", {"CHECK": "a b"}, 2), ("a check that is a command", {"CHECK": "$(id)"}, 2), ("no check", {"CHECK": ""}, 2),
          ("a repository with no owner", {"PG_GOAL_REPOSITORY": "goal"}, 2), ("a repository that is an address", {"PG_GOAL_REPOSITORY": "https://github.com/a/b"}, 2),
          ("a commit of 39 digits", {"PG_GOAL_COMMIT": "c" * 39}, 2), ("a commit that is a branch", {"PG_GOAL_COMMIT": "master"}, 2),
          ("a check kind of its own", {"CHECK_KIND": "weekly"}, 2), ("a budget below 60", {"BUDGET": "59"}, 2), ("a budget above 1500", {"BUDGET": "1501"}, 2),
          ("a budget that is not a number", {"BUDGET": "15m"}, 2), ("a budget with a leading zero", {"BUDGET": "0900"}, 2),
          ("the plain build left out", {"BUILD": "skip"}, 0), ("the plain build asked for by name", {"BUILD": "all"}, 0), ("a build of some other kind", {"BUILD": "some"}, 2),
          ("a build that is a command", {"BUILD": "$(id)"}, 2), ("a nightly check with the build left out", {"CHECK_KIND": "nightly", "BUILD": "skip"}, 2),
          ("problems to keep to, with the build left out", {"ONLY": '["a", "b"]', "BUILD": "skip"}, 0), ("  and cuts given beside", {"ONLY": '["a"]', "BUILD": "skip", "EXTRA_CUTS": ASKED}, 0),
          ("problems to keep to that are no input at all", {"ONLY": ""}, 0), ("problems to keep to, with the build asked for", {"ONLY": '["a"]', "BUILD": "all"}, 2),
          ("problems to keep to, with no word on the build", {"ONLY": '["a"]'}, 2), ("problems to keep to in a nightly check", {"ONLY": '["a"]', "CHECK_KIND": "nightly"}, 2),
          ("  in a nightly check with the build left out", {"ONLY": '["a"]', "CHECK_KIND": "nightly", "BUILD": "skip"}, 2), ("a list that names no problem", {"ONLY": "[]", "BUILD": "skip"}, 2),
          ("problems to keep to that are not JSON", {"ONLY": "[", "BUILD": "skip"}, 2), ("a problem to keep to that is a command", {"ONLY": '["$(id)"]', "BUILD": "skip"}, 2),
          ("a problem named twice", {"ONLY": '["a", "a"]', "BUILD": "skip"}, 2)]
for label, change, want in INPUTS:
    rc = subprocess.run(["bash", os.path.join(HERE, "goal_inputs.sh")], env=dict({"PATH": os.environ["PATH"]}, **dict(GOOD, **change)), capture_output=True, text=True)
    said(rc.returncode == want, "inputs: " + label, rc.stdout.strip()[:40])

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
