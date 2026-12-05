"""Checks, without Lean, what a challenge imports when a problem's manifest names a `module`.

A goal's statements module is named in its goal.toml, and every challenge imports it. A problem's manifest may name
a `module` of its own, the statements module or a module below it: then that problem's challenge imports that module
in its place. A cut's challenge imports the module of its parent and the modules of its children, each once, the
parent's first. A goal with no `module` in any manifest gets the challenges it got before, byte for byte.
Run it with: python3 judge/test_module.py"""
import os, shutil, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import goal_check, judge  # noqa: E402

tmp = tempfile.mkdtemp(); wrong = 0


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-96s %s" % ("ok" if good else "WRONG", label, note))


def refused(f, *a, **kw):
    """The message with which `f` refuses, or None if it does not."""
    try: f(*a, **kw); return None
    except judge.GOAL_ERRORS as e: return "%s: %s" % (type(e).__name__, e)


def make(name, modules, cut_module=None):
    """A goal with the problems a to f, a and d to settle, and three cuts. `modules` gives a problem's `module`, as
    the text that stands after `module = ` in its manifest."""
    goal = os.path.join(tmp, name)
    put = lambda rel, text: (os.makedirs(os.path.dirname(os.path.join(goal, rel)), exist_ok=True), open(os.path.join(goal, rel), "w", encoding="utf-8").write(text))
    put("lean-toolchain", "leanprover/lean4:v4.36.0\n"); put("lake-manifest.json", '{"version": "1.3.0", "packages": []}\n'); put("lakefile.toml", 'name = "g"\n')
    put("proving-ground/goal.toml", 'statements = "G.Statements"\npermitted_axioms = ["propext", "Quot.sound", "Classical.choice"]\n')
    for i in "abcdef":
        put("proving-ground/problems/%s.toml" % i, 'id = "%s"\nkind = "%s"\ntheorem = "G.%s"\nstatement = "G.%s.Statement"\n%s' % (
            i, "settle" if i in "ad" else "prove", i, i, "module = %s\n" % modules[i] if i in modules else ""))
    put("proving-ground/cuts/a_by_b_c.toml", 'id = "a_by_b_c"\nparent = "a"\nchildren = ["b", "c"]\ntheorem = "G.a_by_b_c"\n' + ("module = %s\n" % cut_module if cut_module else ""))
    put("proving-ground/cuts/c_by_d_e.toml", 'id = "c_by_d_e"\nparent = "c"\nchildren = ["d", "e"]\ntheorem = "G.c_by_d_e"\n')
    put("proving-ground/cuts/a_by_f_c_b.toml", 'id = "a_by_f_c_b"\nparent = "a"\nchildren = ["f", "c", "b"]\ntheorem = "G.a_by_f_c_b"\n')
    return goal


X, Y = '"G.Statements.x"', '"G.Statements.x.y"'
plain = make("plain", {})
# a and f in the statements module, b and c in a module below it, d and e in a module below that
mod = make("mod", {"b": X, "c": X, "d": Y, "e": Y})
text = lambda goal, ident, kind, cut=None: judge.plan(goal, ident, kind, cut)["challenge_text"]

# ---- a goal with no module in any manifest is as it was ----
said(text(plain, "b", "proof") == "import G.Statements\n\ntheorem G.b : G.b.Statement := sorry\n", "no module: a problem's challenge imports the statements module, as before")
said(text(plain, "a", "refutation") == "import G.Statements\n\ntheorem G.a_neg : ¬ G.a.Statement := sorry\n", "no module: a negation's challenge too")
said(text(plain, "a_by_b_c", "cut") == "import G.Statements\n\ntheorem G.a_by_b_c (h1 : G.b.Statement) (h2 : G.c.Statement) : G.a.Statement := sorry\n", "no module: a cut's challenge imports the statements module once")

# ---- a problem's challenge imports its module, and nothing else ----
said(text(mod, "b", "proof") == "import G.Statements.x\n\ntheorem G.b : G.b.Statement := sorry\n", "a problem with a module: its challenge imports that module in the statements module's place")
said(text(mod, "d", "proof") == "import G.Statements.x.y\n\ntheorem G.d : G.d.Statement := sorry\n", "a problem with a module two below: its challenge imports that one")
said(text(mod, "d", "refutation") == "import G.Statements.x.y\n\ntheorem G.d_neg : ¬ G.d.Statement := sorry\n", "a problem to settle with a module: the negation's challenge imports the module")
said(text(mod, "a", "proof") == text(plain, "a", "proof") and text(mod, "f", "proof") == text(plain, "f", "proof") and text(mod, "a", "refutation") == text(plain, "a", "refutation"),
     "a problem without one, in a goal where others have one: its challenge is as before, byte for byte")
p, q = judge.plan(mod, "b", "proof"), judge.plan(plain, "b", "proof")
said({k: v for k, v in p.items() if k != "challenge_text"} == {k: v for k, v in q.items() if k != "challenge_text"}, "a module changes the challenge's text and nothing else of the plan")

# ---- a cut's challenge imports the modules of its parent and its children ----
said(text(mod, "a_by_b_c", "cut") == "import G.Statements\nimport G.Statements.x\n\ntheorem G.a_by_b_c (h1 : G.b.Statement) (h2 : G.c.Statement) : G.a.Statement := sorry\n",
     "a cut: the parent's module first, then the children's, and a module two children share once")
said(text(mod, "c_by_d_e", "cut") == "import G.Statements.x\nimport G.Statements.x.y\n\ntheorem G.c_by_d_e (h1 : G.d.Statement) (h2 : G.e.Statement) : G.c.Statement := sorry\n",
     "a cut whose parent has a module: that module, and not the statements module, comes first")
said(text(mod, "a_by_f_c_b", "cut") == "import G.Statements\nimport G.Statements.x\n\ntheorem G.a_by_f_c_b (h1 : G.f.Statement) (h2 : G.c.Statement) (h3 : G.b.Statement) : G.a.Statement := sorry\n",
     "a cut with a child in the parent's module: that module is not imported twice")
order = make("order", {"b": Y, "c": X})
said(text(order, "a_by_b_c", "cut").split("\n")[:3] == ["import G.Statements", "import G.Statements.x.y", "import G.Statements.x"], "a cut: the children's modules stand in the children's order")
said(text(order, "a_by_f_c_b", "cut").split("\n")[:3] == ["import G.Statements", "import G.Statements.x", "import G.Statements.x.y"], "a cut: with the children in another order, in that order")
GIVEN = {"parent": "c", "children": ["d", "e"], "theorem": "G.c_by_d_e"}
said(text(mod, "outside", "cut", GIVEN) == text(mod, "c_by_d_e", "cut"), "a cut that is given as inputs imports what a cut of the goal's own with the same parent and children does")
said(judge.plan(make("cutmod", {"b": X, "c": X}, cut_module='"G.Statements.x"'), "a_by_b_c", "cut") == judge.plan(make("cutmod2", {"b": X, "c": X}), "a_by_b_c", "cut")
     and judge.plan(make("cutmod3", {}, cut_module='"Proofs.a"'), "a_by_b_c", "cut") == judge.plan(plain, "a_by_b_c", "cut"), "a cut's own manifest: a `module` there is not read, whatever it says")

# ---- a trial: its control and its challenge import the same modules of the goal ----
TRIAL = {"parent": "c", "children": ["d", "n"], "theorem": "ProvingGround.Cuts.t", "new_children": {"n": "N.One.Statement"}}
t = judge.plan(mod, "t", "cut_trial", TRIAL)
said(t["challenge_text"] == "import G.Statements.x\nimport G.Statements.x.y\nimport Cuts.t.Statements\n\ntheorem ProvingGround.Cuts.t (h1 : G.d.Statement) (h2 : N.One.Statement) : G.c.Statement := sorry\n",
     "a trial: the modules of the parent and of the children the goal has, and then the trial's own statements")
said(t["control_text"] == "import G.Statements.x\nimport G.Statements.x.y\n\ntheorem ProvingGround.Cuts.t (h1 : G.d.Statement) : G.c.Statement := sorry\n", "a trial: the control imports the same modules of the goal, and not the trial's statements")
t0 = judge.plan(plain, "t", "cut_trial", TRIAL)
said(t0["challenge_text"].startswith("import G.Statements\nimport Cuts.t.Statements\n\n") and t0["control_text"].startswith("import G.Statements\n\n"), "a trial on a goal with no module: as before")

# ---- what a module may be ----
same = make("same", {"b": '"G.Statements"'})
said(text(same, "b", "proof") == text(plain, "b", "proof") and text(same, "a_by_b_c", "cut") == text(plain, "a_by_b_c", "cut"), "a module that is the statements module itself: as if none were named")
BAD = [("a challenge", '"Problems.a"'), ("an answer", '"Proofs.a"'), ("an implication", '"Cuts.a_by_b_c"'), ("another module of the goal's library", '"G.Other"'), ("the library's root", '"G"'),
       ("a name that only begins as the statements module does", '"G.StatementsX"'), ("a name that begins so, with more below", '"G.StatementsX.y"'), ("a name above with the right end", '"H.G.Statements.x"'),
       ("more than a name", '"G.Statements.x\\nimport Proofs.a"'), ("a name with a space", '"G.Statements.x y"'), ("a name that ends in a dot", '"G.Statements."'), ("a path", '"G/Statements/x"'),
       ("an empty text", '""'), ("a number", "7"), ("a list", '["G.Statements.x"]'), ("a truth value", "true")]
for label, value in BAD:
    g = make("bad%d" % BAD.index((label, value)), {"b": value})
    why = [refused(judge.plan, g, "b", "proof"), refused(judge.plan, g, "a_by_b_c", "cut"), refused(judge.plan, g, "outside", "cut", {"parent": "a", "children": ["b"], "theorem": "G.x"}),
           refused(judge.plan, g, "t", "cut_trial", {"parent": "b", "children": ["n"], "theorem": "ProvingGround.Cuts.t", "new_children": {"n": "N.One.Statement"}})]
    said(all(why), "a module that is %s: refused for the problem, for a cut of the goal's that names it, for a given cut and for a trial" % label, (why[0] or "PLANNED")[:60])
    no, found = goal_check.precheck(g)
    said(no is not None and no[0] == "manifest_unreadable" and refused(judge.plan, g, "c", "proof") is None, "   and a goal check fails such a goal before it builds anything, as it does for a manifest it cannot read", (no or ("PASSED",))[0])
neg = make("badneg", {"a": '"Proofs.a"'})
said(refused(judge.plan, neg, "a", "refutation") is not None and refused(judge.plan, neg, "a_by_b_c", "cut") is not None, "a module that is an answer, on a problem to settle: refused for its negation and for a cut it is the parent of")
said(goal_check.precheck(mod)[0] is None and goal_check.precheck(plain)[0] is None, "a goal check lets through a goal whose modules are below its statements module, and one with none")

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong); sys.exit(1 if wrong else 0)
