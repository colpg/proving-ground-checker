"""Checks, without Lean, how a cut that is in no manifest of the goal reaches the judge: what the three inputs of a
check may hold, what the plan makes of them, and that the plan is the one a cut of the goal's own with the same
parent, children and theorem gets.

A cut that was proposed from outside the goal's repository is in no file of the goal. So its parent, its
children and its theorem's name arrive as inputs, and everything else must be as for a cut of the goal's own: the hypotheses are
the children's statements in the order given, the conclusion is the parent's, the answer is Cuts/<id>.lean.
Run it with: python3 judge/test_given_cut.py"""
import contextlib, io, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import judge  # noqa: E402

tmp = tempfile.mkdtemp(); wrong = 0


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-78s %s" % ("ok" if good else "WRONG", label, note))


def refused(f, *a, **kw):
    """The message with which `f` refuses, or None if it does not."""
    try: f(*a, **kw); return None
    except judge.GOAL_ERRORS as e: return "%s: %s" % (type(e).__name__, e)


# ---- a small goal: four problems, and one cut of its own ----
goal = os.path.join(tmp, "g")
put = lambda rel, text: (os.makedirs(os.path.dirname(os.path.join(goal, rel)), exist_ok=True), open(os.path.join(goal, rel), "w", encoding="utf-8").write(text))
put("proving-ground/goal.toml", 'statements = "G.Statements"\npermitted_axioms = ["propext", "Quot.sound", "Classical.choice"]\n')
for i in ("a", "b", "c", "d"): put("proving-ground/problems/%s.toml" % i, 'id = "%s"\nkind = "prove"\ntheorem = "G.%s"\nstatement = "G.%s.Statement"\n' % (i, i, i))
put("proving-ground/cuts/own.toml", 'id = "own"\nparent = "a"\nchildren = ["b", "c"]\ntheorem = "G.a_by_b_c"\n')
SAME = {"parent": "a", "children": ["b", "c"], "theorem": "G.a_by_b_c"}

# ---- what the three inputs may hold ----
said(judge.given_cut("", "", "") is None, "inputs: none of the three given is no cut")
said(judge.given_cut("a", "b,c", "G.a_by_b_c") == SAME, "inputs: a parent, two children with a comma between them, and a name are a cut")
said(judge.given_cut("a", ["b", "c"], "G.a_by_b_c") == SAME, "inputs: the children may be a list as well")
said(len(judge.given_cut("a", ",".join("k%d" % i for i in range(12)), "G.x")["children"]) == 12, "inputs: twelve children are a cut")
said(judge.given_cut("a", "b", "G.x") == {"parent": "a", "children": ["b"], "theorem": "G.x"}, "inputs: one child is a cut")
BAD = [("only a parent", ("a", "", "")), ("only children", ("", "b,c", "")), ("only a theorem", ("", "", "G.x")), ("no theorem", ("a", "b,c", "")), ("no parent", ("", "b,c", "G.x")),
       ("a parent and a theorem and no child", ("a", "", "G.x")), ("thirteen children", ("a", ",".join("k%d" % i for i in range(13)), "G.x")), ("a child named twice", ("a", "b,c,b", "G.x")),
       ("a child that is the parent", ("a", "b,a", "G.x")), ("a parent that is no identifier", ("A", "b,c", "G.x")), ("a child that is no identifier", ("a", "b,C", "G.x")),
       ("an empty child", ("a", "b,,c", "G.x")), ("a comma at the end", ("a", "b,c,", "G.x")), ("a space after the comma", ("a", "b, c", "G.x")), ("a child that is a path", ("a", "b,../c", "G.x")),
       ("a theorem that is more than a name", ("a", "b,c", "G.x := sorry")), ("a theorem with a space", ("a", "b,c", "G.x y")), ("a theorem with a line break", ("a", "b,c", "G.x\ntheorem G.y")),
       ("a theorem with a binder", ("a", "b,c", "G.x (h : False)")), ("a theorem longer than a name may be", ("a", "b,c", "G." + "x" * judge.MAX_NAME)),
       ("children that are a number", ("a", 7, "G.x")), ("a parent that is a list", (["a"], "b,c", "G.x"))]
for label, given in BAD:
    why = refused(judge.given_cut, *given)
    said(why is not None, "inputs: refused for " + label, (why or "READ AS A CUT")[:70])

# ---- the plan of a cut that is given ----
own = judge.plan(goal, "own", "cut"); given = judge.plan(goal, "outside_cut", "cut", SAME)
swap = lambda p: {k: (v.replace("own", "outside_cut") if isinstance(v, str) else v) for k, v in p.items()}
said("cut" not in own and {k: v for k, v in given.items() if k != "cut"} == swap(own), "plan: a given cut is planned as a cut of the goal's own with the same parent, children and theorem",
     given["challenge_text"].split("\n")[2][:70])
said(given["challenge_text"] == "import G.Statements\n\ntheorem G.a_by_b_c (h1 : G.b.Statement) (h2 : G.c.Statement) : G.a.Statement := sorry\n", "plan:   and its challenge is written from the manifests of the problems it names")
said((given["challenge_module"], given["solution_module"], given["answer_path"], given["theorem"]) == ("Problems.cut_outside_cut", "Cuts.outside_cut", "Cuts/outside_cut.lean", "G.a_by_b_c"),
     "plan:   under its own id: Problems.cut_<id>, Cuts.<id>, Cuts/<id>.lean")
said(given.get("cut") == SAME and "cut" not in judge.plan(goal, "a", "proof"), "plan:   and the plan says which cut it is, which no other plan does")
other = judge.plan(goal, "outside_cut", "cut", dict(SAME, children=["c", "b"]))
said("(h1 : G.c.Statement) (h2 : G.b.Statement)" in other["challenge_text"] and other["challenge_text"] != given["challenge_text"], "plan: the hypotheses are in the order the children were given")
said("(h3 : G.d.Statement)" in judge.plan(goal, "outside_cut", "cut", dict(SAME, children=["b", "c", "d"]))["challenge_text"], "plan: three children make three hypotheses")
said(judge.plan(goal, "outside_cut", "cut", dict(SAME, children=["b"]))["challenge_text"] == "import G.Statements\n\ntheorem G.a_by_b_c (h1 : G.b.Statement) : G.a.Statement := sorry\n", "plan: one child makes one hypothesis")
PLAN_BAD = [("an id that names a cut of the goal's own", ("own", "cut", SAME)), ("a child the goal does not have", ("outside_cut", "cut", dict(SAME, children=["b", "nope"]))),
            ("a parent the goal does not have", ("outside_cut", "cut", dict(SAME, parent="nope"))), ("an id that is no identifier", ("Agent Cut", "cut", SAME)), ("an id that is a path", ("../own", "cut", SAME)),
            ("a cut given with a proof", ("a", "proof", SAME)), ("a cut given with a refutation", ("a", "refutation", SAME)), ("no child", ("outside_cut", "cut", dict(SAME, children=[]))),
            ("a child named twice", ("outside_cut", "cut", dict(SAME, children=["b", "b"]))), ("a child that is the parent", ("outside_cut", "cut", dict(SAME, children=["a", "b"]))),
            ("a theorem that is more than a name", ("outside_cut", "cut", dict(SAME, theorem="G.x := sorry"))), ("a cut with nothing in it", ("outside_cut", "cut", {})),
            ("a cut with no theorem", ("outside_cut", "cut", {"parent": "a", "children": ["b", "c"]}))]
for label, (ident, kind, cut) in PLAN_BAD:
    why = refused(judge.plan, goal, ident, kind, cut)
    said(why is not None, "plan: refused for " + label, (why or "PLANNED")[:70])
# A link under the id of a cut is a cut of the goal's own too, even one that points nowhere.
os.symlink("nowhere.toml", os.path.join(goal, "proving-ground", "cuts", "linked.toml"))
said(refused(judge.plan, goal, "linked", "cut", SAME) is not None, "plan: refused for an id under which the goal holds a link")
said(refused(judge.plan, goal, "outside_cut", "cut") is not None, "plan: a cut that is in no manifest and is not given is refused, as before")
said(judge.plan(goal, "own", "cut")["challenge_text"] == own["challenge_text"], "plan: a cut of the goal's own is planned as before")

# ---- the check workflow's inputs ----
GOOD = {"SUBMISSION": "0d6b2a52-7c1e-4d0a-9d55-3d0c1f0e8a11", "PG_GOAL_REPOSITORY": "colpg/proving-ground-goal-template", "PG_GOAL_COMMIT": "c" * 40, "PROBLEM": "outside_cut", "ANSWER_KIND": "cut",
        "ANSWER_URL": "https://%s/x" % next(l.strip() for l in open(os.path.join(os.path.dirname(HERE), "allowed-answer-hosts.txt")) if l.strip() and not l.startswith("#")),
        "ANSWER_SHA256": "a" * 64, "BUDGET": "900"}
CUT = {"CUT_PARENT": "a", "CUT_CHILDREN": "b,c", "CUT_THEOREM": "G.a_by_b_c"}
INPUTS = [("a cut of the goal's own: none of the three", {}, 0), ("a proof: none of the three", {"ANSWER_KIND": "proof"}, 0), ("the three as empty texts", {"CUT_PARENT": "", "CUT_CHILDREN": "", "CUT_THEOREM": ""}, 0),
          ("a cut that is given", CUT, 0), ("a cut that is given, with twelve children", dict(CUT, CUT_CHILDREN=",".join("k%d" % i for i in range(12))), 0),
          ("a cut given with a proof", dict(CUT, ANSWER_KIND="proof"), 2), ("a cut given with a refutation", dict(CUT, ANSWER_KIND="refutation"), 2),
          ("a parent alone", {"CUT_PARENT": "a"}, 2), ("children alone", {"CUT_CHILDREN": "b,c"}, 2), ("a theorem alone", {"CUT_THEOREM": "G.x"}, 2), ("a cut that is given, with one child", dict(CUT, CUT_CHILDREN="b"), 0), ("a parent and a theorem and no child", dict(CUT, CUT_CHILDREN=""), 2),
          ("thirteen children", dict(CUT, CUT_CHILDREN=",".join("k%d" % i for i in range(13))), 2), ("a child named twice", dict(CUT, CUT_CHILDREN="b,b"), 2), ("a child that is the parent", dict(CUT, CUT_CHILDREN="a,b"), 2),
          ("children that are a command", dict(CUT, CUT_CHILDREN="b,$(id)"), 2), ("a theorem that is a command", dict(CUT, CUT_THEOREM="$(id)"), 2), ("a theorem that is more than a name", dict(CUT, CUT_THEOREM="G.x := sorry"), 2),
          ("a theorem that is an option of the judge", dict(CUT, CUT_THEOREM="--out"), 2), ("a parent that is an option of the judge", dict(CUT, CUT_PARENT="--goal"), 2)]
for label, change, want in INPUTS:
    rc = subprocess.run(["bash", os.path.join(HERE, "inputs.sh")], env=dict({"PATH": os.environ["PATH"]}, **dict(GOOD, **change)), capture_output=True, text=True)
    said(rc.returncode == want, "check inputs: " + label, (rc.stdout.strip().split("\n") or [""])[-1][:44])

# ---- the judge's command line hands the three on, and an empty one is no cut ----
import argparse  # noqa: E402
src = open(os.path.join(HERE, "judge.py"), encoding="utf-8").read()
said(src.count("cut=given()") == 2 and src.count("return given_cut(A.cut_parent, A.cut_children, A.cut_theorem)") == 1, "command line: the challenge step and the answer step both read the three options")
plan_file = os.path.join(tmp, "plan.json"); json.dump(dict({k: given.get(k) for k in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "cut")}, fingerprint="0" * 64), open(plan_file, "w"))
v = subprocess.run([sys.executable, os.path.join(HERE, "judge.py"), "verdict", "--plan", plan_file, "--fingerprint", "0" * 64, "--challenge", os.path.join(tmp, "none.ndjson"), "--answer-dir", tmp, "--jobs", "challenge=failure,answer=success"],
                   capture_output=True, text=True, env={"PATH": os.environ["PATH"]})
V = json.loads(v.stdout) if v.returncode == 0 and v.stdout.strip().startswith("{") else {}
said(V.get("outcome") == "fault" and V.get("reason_code") == "challenge_job" and "cut" not in V, "verdict: a cut whose challenge could not be made ends as a fault, as any problem's does", "%s %s" % (V.get("outcome"), V.get("reason_code")))


def verdict_of(plan):
    """The verdict step on a plan, with the controls replaced by ones that pass and an answer job that reports a
    build that failed: so no Lean is needed, and the verdict is the rejection the answer job named."""
    d = tempfile.mkdtemp(dir=tmp); ch = os.path.join(d, "challenge.ndjson"); open(ch, "wb").write(b"a challenge's export\n")
    json.dump(dict({k: plan[k] for k in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "cut") if k in plan}, fingerprint=judge.sha_file(ch)), open(os.path.join(d, "plan.json"), "w"))
    json.dump({"state": "rejected", "reason_code": "build_failed", "message": "the answer does not build", "answer_sha256": "a" * 64}, open(os.path.join(d, "answer.json"), "w"))
    keep = (judge.controls, sys.argv); out = io.StringIO()
    judge.controls = lambda after=False: (True, {})
    sys.argv = ["judge.py", "verdict", "--plan", os.path.join(d, "plan.json"), "--fingerprint", judge.sha_file(ch), "--challenge", ch, "--answer-dir", d, "--jobs", "challenge=success,answer=success"]
    try:
        with contextlib.redirect_stdout(out): judge.main()
    finally: judge.controls, sys.argv = keep
    return json.loads(out.getvalue())


V = verdict_of(given)
said((V.get("outcome"), V.get("reason_code"), V.get("problem"), V.get("answer_kind")) == ("rejected", "build_failed", "outside_cut", "cut") and V.get("cut") == SAME, "verdict: for a cut that was given, it says which cut it judged",
     json.dumps(V.get("cut"))[:70])
V = verdict_of(own)
said((V.get("outcome"), V.get("problem")) == ("rejected", "own") and "cut" not in V, "verdict: for a cut of the goal's own it is as it was, with no such field")

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
