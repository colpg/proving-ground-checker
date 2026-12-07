"""Checks, without Lean, the trial of a cut proposal: what its inputs and its bundle may hold, what the plan makes of
them, the form screen for a library and for statements, the steps by which the trial's challenge is made, the type
its theorem must have in the challenge's export, and what the verdict says for each way the jobs can end.

A trial judges a cut some of whose children are no problems of the goal yet, before anybody takes it into the goal.
It admits nothing: its verdict is all there is. So two things matter. It must never say `accepted` when the type of
the trial's theorem in the challenge's export is not exactly the hypotheses and the conclusion the trial names. And
whatever in the proposal's own texts stops the challenge from being made must be a rejection, not a fault.

The steps that run `lake` are replaced here by stand-ins, and the exports are small ones written here in
lean4export's format. The corpus runs the real steps on the template.
Run it with: python3 judge/test_cut_trial.py"""
import contextlib, io, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import judge  # noqa: E402

tmp = tempfile.mkdtemp(); wrong = 0; n = 0


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-96s %s" % ("ok" if good else "WRONG", label, note))


def refused(f, *a, **kw):
    """The message with which `f` refuses, or None if it does not."""
    try: f(*a, **kw); return None
    except (judge.NotABundle,) + judge.GOAL_ERRORS as e: return "%s: %s" % (type(e).__name__, e)


def fresh(extra=()):
    """A small goal: four problems and one cut of its own, and no Problems/, Proofs/ or Cuts/."""
    global n
    n += 1; g = os.path.join(tmp, "g%d" % n)
    put = lambda rel, text: (os.makedirs(os.path.dirname(os.path.join(g, rel)), exist_ok=True), open(os.path.join(g, rel), "w", encoding="utf-8").write(text))
    put("proving-ground/goal.toml", 'statements = "G.Statements"\npermitted_axioms = ["propext", "Quot.sound", "Classical.choice"]\n')
    for i in ("a", "b", "c", "d"): put("proving-ground/problems/%s.toml" % i, 'id = "%s"\nkind = "prove"\ntheorem = "G.%s"\nstatement = "G.%s.Statement"\n' % (i, i, i))
    put("proving-ground/cuts/own.toml", 'id = "own"\nparent = "a"\nchildren = ["b", "c"]\ntheorem = "G.a_by_b_c"\n')
    for rel, text in extra: put(rel, text)
    return g


goal = fresh(); TH = "ProvingGround.Cuts.t"; NEW = {"n1": "N.One.Statement"}
TRIAL = {"parent": "a", "children": ["n1", "b"], "theorem": TH, "new_children": NEW}

# ---- what the four inputs may hold ----
said(judge.given_trial("t", "a", "n1,b", TH, json.dumps(NEW)) == TRIAL, "inputs: a parent, children, the theorem of the cut's id and one new child are a trial")
said(judge.given_trial("t", "a", ["n1", "b"], TH, NEW) == TRIAL, "inputs: the children may be a list and the new children a map as well")
one = refused(judge.given_trial, "t", "a", "n1", TH, NEW)
said(one is None, "inputs: one child, which is new, is a trial", one or "")
both = judge.given_trial("t", "a", "n2,b,n1", TH, {"n1": "N.One", "n2": "N.Two"})
said(list(both["new_children"]) == ["n2", "n1"], "inputs: the new children are kept in the children's order")
said(len(judge.given_trial("t", "a", ",".join("k%d" % i for i in range(12)), TH, {"k%d" % i: "N.S%d" % i for i in range(12)})["new_children"]) == 12, "inputs: twelve children, all new, are a trial")
BAD = [("no new child", ("t", "a", "n1,b", TH, "")), ("an empty map of new children", ("t", "a", "n1,b", TH, "{}")), ("new children that are not JSON", ("t", "a", "n1,b", TH, "{n1}")),
       ("new children that are a list", ("t", "a", "n1,b", TH, '["n1"]')), ("new children that are a text", ("t", "a", "n1,b", TH, '"n1"')), ("a new child that is no child of the cut", ("t", "a", "n1,b", TH, '{"n9": "N.One"}')),
       ("a new child named twice", ("t", "a", "n1,b", TH, '{"n1": "N.One", "n1": "N.Two"}')), ("a statement that is more than a name", ("t", "a", "n1,b", TH, '{"n1": "N.One := True"}')),
       ("a statement with a space", ("t", "a", "n1,b", TH, '{"n1": "N One"}')), ("a statement with a line break", ("t", "a", "n1,b", TH, '{"n1": "N.One\\ntheorem x"}')),
       ("a statement that is a number", ("t", "a", "n1,b", TH, '{"n1": 7}')), ("a statement that is a map", ("t", "a", "n1,b", TH, '{"n1": {"name": "N.One"}}')),
       ("a statement that is empty", ("t", "a", "n1,b", TH, '{"n1": ""}')), ("a statement longer than a name may be", ("t", "a", "n1,b", TH, json.dumps({"n1": "N." + "x" * judge.MAX_NAME}))),
       ("a theorem that is not the cut's own", ("t", "a", "n1,b", "G.a_by_n1_b", NEW)), ("the theorem of another cut's id", ("t", "a", "n1,b", "ProvingGround.Cuts.u", NEW)),
       ("an id that is no identifier", ("T 1", "a", "n1,b", "ProvingGround.Cuts.T 1", NEW)), ("an id that is a path", ("../t", "a", "n1,b", "ProvingGround.Cuts.../t", NEW)),
       ("no parent, no children and no theorem", ("t", "", "", "", NEW)), ("no children", ("t", "a", "", TH, NEW)), ("a new child that is the parent", ("t", "a", "a,b", TH, {"a": "N.One"})),
       ("a child named twice", ("t", "a", "n1,n1", TH, NEW)), ("thirteen children", ("t", "a", ",".join("k%d" % i for i in range(13)), TH, {"k0": "N.One"})),
       ("new children longer than the input may be", ("t", "a", "n1,b", TH, json.dumps(NEW) + " " * judge.MAX_NEW_CHILDREN)), ("new children that are a number", ("t", "a", "n1,b", TH, 7))]
for label, given in BAD:
    why = refused(judge.given_trial, *given)
    said(why is not None, "inputs: refused for " + label, (why or "READ AS A TRIAL")[:60])

# ---- the plan of a trial ----
p = judge.plan(goal, "t", "cut_trial", TRIAL)
said(p["challenge_text"] == "import G.Statements\nimport Cuts.t.Statements\n\ntheorem ProvingGround.Cuts.t (h1 : N.One.Statement) (h2 : G.b.Statement) : G.a.Statement := sorry\n",
     "plan: the challenge is the cut's, it imports the trial's statements too, and a new child's hypothesis is the name given")
said(p["control_text"] == "import G.Statements\n\ntheorem ProvingGround.Cuts.t (h1 : G.b.Statement) : G.a.Statement := sorry\n", "plan: the control is the same challenge without the new child and without that import")
said((p["challenge_module"], p["solution_module"], p["answer_path"], p["theorem"], p["answer_kind"]) == ("Problems.cut_t", "Cuts.t", "Cuts/t.lean", TH, "cut_trial"), "plan: under the cut's id: Problems.cut_<id>, Cuts.<id>, Cuts/<id>.lean")
said(p["trial"] == {"hypotheses": ["N.One.Statement", "G.b.Statement"], "conclusion": "G.a.Statement"} and p["cut"] == TRIAL, "plan: it names the type the theorem must have, and says which cut it is")
turned = judge.plan(goal, "t", "cut_trial", dict(TRIAL, children=["b", "n1"]))
said("(h1 : G.b.Statement) (h2 : N.One.Statement)" in turned["challenge_text"] and turned["trial"]["hypotheses"] == ["G.b.Statement", "N.One.Statement"], "plan: the hypotheses are in the order the children were given")
alone = judge.plan(goal, "t", "cut_trial", dict(TRIAL, children=["n1"]))
said(alone["control_text"] == "import G.Statements\n\ntheorem ProvingGround.Cuts.t  : G.a.Statement := sorry\n" and alone["trial"]["hypotheses"] == ["N.One.Statement"], "plan: with every child new, the control has no hypothesis")
said("trial" not in judge.plan(goal, "own", "cut") and "trial" not in judge.plan(goal, "t", "cut", {k: TRIAL[k] for k in ("parent", "theorem")} | {"children": ["b", "c"]}) and "trial" not in judge.plan(goal, "a", "proof"),
     "plan: no other plan names such a type")
os.symlink("nowhere.toml", os.path.join(goal, "proving-ground", "problems", "linked.toml"))
PLAN_BAD = [("a new child under the id of a problem of the goal", ("t", "cut_trial", dict(TRIAL, children=["b", "c"], new_children={"b": "N.One"}))),
            ("a new child under an id the goal holds a link for", ("t", "cut_trial", dict(TRIAL, children=["linked", "b"], new_children={"linked": "N.One"}))),
            ("a child that is neither a problem of the goal nor new", ("t", "cut_trial", dict(TRIAL, children=["n1", "nope"]))), ("a parent the goal does not have", ("t", "cut_trial", dict(TRIAL, parent="nope"))),
            ("an id that names a cut of the goal's own", ("own", "cut_trial", dict(TRIAL, theorem="ProvingGround.Cuts.own"))), ("a trial that is given no cut", ("t", "cut_trial", None)),
            ("a trial with no new child", ("t", "cut_trial", {k: TRIAL[k] for k in ("parent", "children", "theorem")})), ("a trial whose theorem is not the cut's own", ("t", "cut_trial", dict(TRIAL, theorem="G.t"))),
            ("new children given with a cut", ("t", "cut", TRIAL)), ("new children given with a proof", ("a", "proof", TRIAL)), ("a statement that is more than a name", ("t", "cut_trial", dict(TRIAL, new_children={"n1": "N.One := True"})))]
for label, (ident, kind, cut) in PLAN_BAD:
    why = refused(judge.plan, goal, ident, kind, cut)
    said(why is not None, "plan: refused for " + label, (why or "PLANNED")[:60])

# ---- the check workflow's inputs ----
GOOD = {"SUBMISSION": "0d6b2a52-7c1e-4d0a-9d55-3d0c1f0e8a11", "PG_GOAL_REPOSITORY": "colpg/proving-ground-goal-template", "PG_GOAL_COMMIT": "c" * 40, "PROBLEM": "t", "ANSWER_KIND": "cut_trial",
        "ANSWER_URL": "https://%s/x" % next(l.strip() for l in open(os.path.join(os.path.dirname(HERE), "allowed-answer-hosts.txt")) if l.strip() and not l.startswith("#")),
        "ANSWER_SHA256": "a" * 64, "BUDGET": "900", "CUT_PARENT": "a", "CUT_CHILDREN": "n1,b", "CUT_THEOREM": TH, "NEW_CHILDREN": json.dumps(NEW)}
INPUTS = [("a trial", {}, 0), ("a trial whose one child is new", {"CUT_CHILDREN": "n1"}, 0), ("a trial with no new children", {"NEW_CHILDREN": ""}, 2), ("a trial with an empty map of them", {"NEW_CHILDREN": "{}"}, 2),
          ("a trial with nothing but its kind", {"CUT_PARENT": "", "CUT_CHILDREN": "", "CUT_THEOREM": "", "NEW_CHILDREN": ""}, 2), ("a trial whose theorem is not the cut's own", {"CUT_THEOREM": "G.a_by_n1_b"}, 2),
          ("a trial whose theorem is another id's", {"PROBLEM": "u"}, 2), ("a new child that is no child of the cut", {"NEW_CHILDREN": '{"n9": "N.One"}'}, 2), ("new children that are a command", {"NEW_CHILDREN": "$(id)"}, 2),
          ("a statement that is a command", {"NEW_CHILDREN": '{"n1": "$(id)"}'}, 2), ("a statement that is an option of the judge", {"NEW_CHILDREN": '{"n1": "--out"}'}, 2),
          ("new children given with a cut", {"ANSWER_KIND": "cut"}, 2), ("new children given with a proof", {"ANSWER_KIND": "proof", "CUT_PARENT": "", "CUT_CHILDREN": "", "CUT_THEOREM": ""}, 2),
          ("a cut that is given, with no new children, as before", {"ANSWER_KIND": "cut", "NEW_CHILDREN": "", "CUT_CHILDREN": "b,c"}, 0), ("a kind of its own", {"ANSWER_KIND": "trial"}, 2)]
for label, change, want in INPUTS:
    rc = subprocess.run(["bash", os.path.join(HERE, "inputs.sh")], env=dict({"PATH": os.environ["PATH"]}, **dict(GOOD, **change)), capture_output=True, text=True)
    said(rc.returncode == want, "check inputs: " + label, (rc.stdout.strip().split("\n") or [""])[-1][:52])

# ---- the bundle ----
LIB, STM, IMP = "def N.gates : Nat := 4\n", "import Cuts.t.Library\n\nabbrev N.One.Statement : Prop := N.gates = 4\n", "import Cuts.t.Statements\n\ntheorem ProvingGround.Cuts.t (h1 : N.One.Statement) (h2 : G.b.Statement) : G.a.Statement := sorry\n"
bundle = lambda **kw: json.dumps(dict({"statements": STM, "library": LIB, "implication": IMP}, **kw)).encode("utf-8")
texts, no = judge.read_bundle(bundle())
said(no is None and texts == {"statements": STM.encode(), "library": LIB.encode(), "implication": IMP.encode()}, "bundle: three texts are read, each as its bytes")
said(judge.read_bundle(bundle(library=None))[0]["library"] is None and judge.read_bundle(bundle(library=""))[0]["library"] == b"", "bundle: a library that is null is no library, and an empty one is a library")
texts, no = judge.read_bundle(b" " * (judge.MAX_ANSWER + 1))
said(texts is None and no[0] == "too_large", "bundle: one larger than an answer may be is refused as too large", str(no)[:60])
lone = judge.read_bundle(b'{"statements": "abbrev x \\ud800", "library": null, "implication": "x"}')[0]["statements"]
said(judge.screen(lone, None, overlay=True)[0] == "not_utf8", "bundle: a text that cannot be written as UTF-8 goes on to the screen, which refuses it")
NOT = [("no bytes at all", None), ("a text and not bytes", "{}"), ("not JSON", b"{"), ("a list", b"[]"), ("bytes that are not UTF-8", b'{"statements": "\xff", "library": null, "implication": ""}'),
       ("no statements", json.dumps({"library": LIB, "implication": IMP}).encode()), ("no library, not even null", json.dumps({"statements": STM, "implication": IMP}).encode()), ("a text too many", bundle(more="x")),
       ("statements that are null", bundle(statements=None)), ("an implication that is null", bundle(implication=None)), ("a library that is a number", bundle(library=7)), ("statements that are a list", bundle(statements=[STM])),
       ("a text given twice", b'{"statements": "a", "statements": "b", "library": null, "implication": "c"}')]
for label, raw in NOT:
    why = refused(judge.read_bundle, raw)
    said(why is not None and why.startswith("NotABundle"), "bundle: no bundle is " + label, (why or "READ")[:60])

# ---- the form screen for a library and for statements ----
SEVEN = ['notation "x" => 1', 'infix:50 " ≺ " => f', 'infixl:65 " ⊕ " => f', 'infixr:35 " ⇒ " => f', 'prefix:max "√" => f', 'postfix:max "!" => f', 'binder_predicate x " > " y:term => `($x > $y)',
         'local notation "x" => 1', 'scoped notation "x" => 1', 'scoped[N] infixl:65 " ⊕ " => f', 'open N in\nnotation "x" => 1', '/-- doc -/\nnotation "x" => 1', '-- a comment that says notation',
         'notation3 "‖" x "‖" => norm x', 'local notation3 "x" => 1', 'scoped[N] notation3 "x" => 1']
for text in SEVEN:
    got = judge.screen(text.encode(), None, overlay=True)
    said(got is not None and got[0] == "runs_code" and "notation" in got[1], "screen: a library or statements are refused for " + text.replace("\n", " / ")[:44], (got[1] if got else "LET THROUGH")[:50])
    said(judge.screen(("theorem X.x : True := trivial\n" + text).encode(), "X.x") is None, "screen:   and an answer may hold it")
    said(judge.screen(text.encode(), None, code=False, overlay=True) is None, "screen:   and with the screen off nothing is refused for it")
for text in ['#eval 1', 'macro "x" : term => `(1)', 'macro_rules | `(x) => `(1)', 'syntax "x" : term', 'elab "x" : command => pure ()', '@[command_elab x] def f := 1', 'initialize x : Nat ← pure 1', 'def f : IO Unit := pure ()']:
    got = judge.screen(text.encode(), None, overlay=True)
    said(got is not None and got[0] == "runs_code", "screen: a library or statements are refused for what an answer is refused for: " + text[:28], (got[1] if got else "LET THROUGH")[:40])
for text in ['abbrev N.One.Statement : Prop := True', 'def notations := 1\ndef notation3s := 5\ndef prefix_sum := 2\ndef infixes := 3\ndef my_postfix := 4', '@[simp] theorem N.t : True := trivial', 'import Mathlib.Data.Nat.Notation', 'instance : Inhabited Nat := ⟨0⟩', '']:
    got = judge.screen(text.encode(), None, overlay=True)
    said(got is None, "screen: a library or statements may hold " + (text.replace("\n", " / ")[:52] or "nothing at all"), "" if got is None else "refused: %s" % got[1][:50])
said(judge.screen(b"\xe2\x80\x8bdef x := 1", None, overlay=True)[0] == "hidden_characters" and judge.screen(b"x" * (judge.MAX_ANSWER + 1), None, overlay=True)[0] == "too_large", "screen: a library or statements are held to an answer's size and characters")
said(judge.runs_code('local notation "x" => 1') is None and judge.screen(b'def x := 1\nnotation "y" => x', "X.x")[0] == "theorem_missing", "screen: for an answer the rule is as it was")

# ---- a small export in lean4export's format, to stand in for a challenge's ----
class Export:
    """Names, levels, expressions and declarations, numbered in the order they come, one JSON value to a line."""
    def __init__(self, version="3.1.0"):
        self.lines = [{"meta": {"exporter": {"name": "lean4export", "version": version}, "format": {"version": version}, "lean": {"version": "4.36.0"}}}]; self.names = {(): 0}; self.exprs = self.levels = 0
    def name(self, parts):
        parts = tuple(parts.split(".")) if isinstance(parts, str) else tuple(parts)
        if parts not in self.names:
            pre = self.name(parts[:-1]); self.names[parts] = len(self.names); last = parts[-1]
            self.lines.append({"in": self.names[parts], "str": {"pre": pre, "str": last}} if isinstance(last, str) else {"in": self.names[parts], "num": {"i": last, "pre": pre}})
        return self.names[parts]
    def level(self): self.levels += 1; self.lines.append({"il": self.levels, "succ": 0}); return self.levels
    def expr(self, word, value): self.lines.append({word: value, "ie": self.exprs}); self.exprs += 1; return self.exprs - 1
    def const(self, name, us=()): return self.expr("const", {"name": self.name(name), "us": list(us)})
    def pi(self, type_, body, binder="h", info="default"): return self.expr("forallE", {"binderInfo": info, "body": body, "name": self.name(binder), "type": type_})
    def arrows(self, hyps, concl):
        """The type S1 → ... → Sn → P, each a constant with no universe level."""
        types = [self.const(h) for h in hyps]; at = self.const(concl)
        for i in reversed(range(len(types))): at = self.pi(types[i], at, "h%d" % (i + 1))
        return at
    def declare(self, name, type_, word="thm", params=()): self.lines.append({word: {"all": [self.name(name)], "levelParams": list(params), "name": self.name(name), "type": type_, "value": type_}}); return self
    def write(self):
        global n
        n += 1; path = os.path.join(tmp, "e%d.ndjson" % n); open(path, "w", encoding="utf-8").write("".join(json.dumps(l, separators=(",", ":"), sort_keys=True) + "\n" for l in self.lines)); return path


HYPS, CONCL = p["trial"]["hypotheses"], p["trial"]["conclusion"]


def exact(hyps=HYPS, concl=CONCL, theorem=TH):
    x = Export(); x.declare("G.b.Statement", x.expr("sort", 0), "def"); return x.declare(theorem, x.arrows(hyps, concl))


# ---- the type the trial's theorem must have in the challenge's export ----
said(judge.altered(exact().write(), p) is None, "export: the hypotheses and the conclusion the trial names, each a bare constant, is the expected type")
said(judge.altered(exact(alone["trial"]["hypotheses"]).write(), alone) is None and judge.altered(exact(turned["trial"]["hypotheses"]).write(), turned) is None, "export:   and so it is for one hypothesis, and for the two in the other order")
twelve = dict(p, trial={"hypotheses": ["N.S%d" % i for i in range(12)], "conclusion": CONCL})
said(judge.altered(exact(twelve["trial"]["hypotheses"]).write(), twelve) is None, "export:   and for twelve")


def other(make):
    """An export that `make` builds and declares the theorem in."""
    x = Export(); make(x); return x.write()


def app(x): f = x.const("N.Wrap"); return x.pi(x.expr("app", {"arg": x.const(HYPS[0]), "fn": f}), x.pi(x.const(HYPS[1]), x.const(CONCL)))
def twice(x): x.declare(TH, x.arrows(HYPS, CONCL)); x.declare(TH, x.const("True"))
def again(x):
    """The theorem's name a second time under a number of its own, with another type."""
    x.declare(TH, x.arrows(HYPS, CONCL)); k = len(x.names); x.lines.append({"in": k, "str": {"pre": x.name("ProvingGround.Cuts"), "str": "t"}}); x.names[("again",)] = k
    x.lines.append({"thm": {"all": [k], "levelParams": [], "name": k, "type": x.const("True"), "value": 0}})
def inductive(x): x.declare(TH, x.arrows(HYPS, CONCL)); x.lines.append({"inductive": {"ctors": [{"name": x.name(TH), "type": 0}], "recs": [], "types": []}})
def out_of_order(x): x.declare(TH, x.arrows(HYPS, CONCL)); x.lines[3], x.lines[4] = x.lines[4], x.lines[3]
def said_twice(x): x.declare(TH, x.arrows(HYPS, CONCL)); x.lines.insert(5, x.lines[4])
def two_keys(x): x.declare(TH, x.arrows(HYPS, CONCL)); x.lines[-1]["def"] = dict(x.lines[-1]["thm"])
def level(x): u = x.level(); x.declare(TH, x.pi(x.const(HYPS[0], [u]), x.pi(x.const(HYPS[1]), x.const(CONCL))))
ALTERED = [
    ("in which the theorem's type is one constant", lambda x: x.declare(TH, x.const("True"))),
    ("in which the conclusion is another constant", lambda x: x.declare(TH, x.arrows(HYPS, "True"))),
    ("in which a hypothesis is another constant", lambda x: x.declare(TH, x.arrows([HYPS[0], "True"], CONCL))),
    ("in which the hypotheses are in another order", lambda x: x.declare(TH, x.arrows(HYPS[::-1], CONCL))),
    ("with a hypothesis fewer", lambda x: x.declare(TH, x.arrows(HYPS[:1], CONCL))),
    ("with a hypothesis more", lambda x: x.declare(TH, x.arrows(HYPS + ["G.c.Statement"], CONCL))),
    ("with the conclusion as one more hypothesis of something else", lambda x: x.declare(TH, x.arrows(HYPS + [CONCL], "True"))),
    ("in which a hypothesis is a constant applied to the one named", lambda x: x.declare(TH, app(x))),
    ("in which a hypothesis carries a universe level", level),
    ("in which a constant's name is the same letters in other parts", lambda x: x.declare(TH, x.arrows(HYPS, ("G", "a.Statement")))),
    ("in which a constant's name has a number for a part", lambda x: x.declare(TH, x.arrows(HYPS, ("G", "a", "Statement", 0)))),
    ("in which a hypothesis is bound implicitly", lambda x: x.declare(TH, x.pi(x.const(HYPS[0]), x.pi(x.const(HYPS[1]), x.const(CONCL)), info="implicit"))),
    ("in which the conclusion is a bound variable", lambda x: x.declare(TH, x.pi(x.const(HYPS[0]), x.pi(x.const(HYPS[1]), x.expr("bvar", 0))))),
    ("in which the theorem has a universe parameter", lambda x: x.declare(TH, x.arrows(HYPS, CONCL), params=[x.name("u")])),
    ("that declares the theorem as a definition", lambda x: x.declare(TH, x.arrows(HYPS, CONCL), "def")),
    ("that declares it as an axiom", lambda x: x.declare(TH, x.arrows(HYPS, CONCL), "axiom")),
    ("that declares it twice", twice),
    ("that declares its name again under another number", again),
    ("that declares its name as a constructor too", inductive),
    ("that does not declare it", lambda x: x.declare("ProvingGround.Cuts.u", x.arrows(HYPS, CONCL))),
    ("that declares it under the same letters in other parts", lambda x: x.declare(("ProvingGround", "Cuts.t"), x.arrows(HYPS, CONCL))),
    ("whose type is a number nothing was given", lambda x: x.declare(TH, 99)),
    ("with two lines out of their order", out_of_order),
    ("with a line said twice", said_twice),
    ("with a declaration under two keys", two_keys),
    ("of another format", lambda x: (x.declare(TH, x.arrows(HYPS, CONCL)), x.lines[0]["meta"]["format"].update(version="4.0.0"))),
    ("with no first line that says its format", lambda x: (x.declare(TH, x.arrows(HYPS, CONCL)), x.lines.pop(0))),
]
for label, make in ALTERED:
    why = judge.altered(other(make), p)
    said(why is not None, "export: not the expected type is an export " + label, (why or "PASSED")[:70])
junk = os.path.join(tmp, "junk.ndjson"); good = open(exact().write(), encoding="utf-8").read()
for label, text in [("that is empty", ""), ("with a line that is not JSON", good.replace('{"in":3', '{"in":3,', 1)), ("with a line that is a list", good + "[]\n"), ("with a line that is a number", good + "7\n"),
                    ("with an empty line", good + "\n"), ("cut off in the middle of a line", good[:-20])]:
    open(junk, "w", encoding="utf-8").write(text); why = judge.altered(junk, p)
    said(why is not None, "export: not the expected type is an export " + label, (why or "PASSED")[:58])
said(judge.altered(os.path.join(tmp, "none.ndjson"), p) is not None, "export: not the expected type is an export that is not there")
said(judge.altered(other(lambda x: x.declare(TH, x.arrows(HYPS, "True"))), p).endswith("is not the constant G.a.Statement") and "hypothesis 2" in judge.altered(other(lambda x: x.declare(TH, x.arrows([HYPS[0], "True"], CONCL))), p),
     "export: the message says which part of the type is not the one named")

# ---- the steps by which the trial's challenge is made, with a stand-in for what runs `lake` ----
T = judge.read_bundle(bundle())[0]


def steps(fail=(), stop=(), texts=T, plan_=p, screen_code=True, held=(), own=("the goal's own\n", "the goal's own\n")):
    """trial_challenge on a fresh goal. `fail` and `stop` name the steps that exit with 1, or that meet a limit of the
    caller's, and `own` is what the two exports of the goal's own statements hold. Returns (what it returned or the
    word `raised`, the steps in order, what was in the goal at each and the command, where the challenge's export goes)."""
    g = fresh([(d + "/x.lean", "") for d in held]); seen = []; exp = os.path.join(g, "out", "challenge.ndjson"); os.makedirs(os.path.dirname(exp))
    def step(cmd, stdout_to=None):
        # An export that does not name the trial's theorem is one of the goal's own statements.
        name = ("export" if TH in cmd else "export:own") if "leanexport" in cmd else cmd[-1]; k = "%s#%d" % (name, sum(1 for s, _, _ in seen if s == name) + 1)
        here = {rel: open(os.path.join(g, rel), "rb").read() for rel in ("Problems/cut_t.lean", "Cuts/t/Library.lean", "Cuts/t/Statements.lean", "Cuts/t.lean") if os.path.exists(os.path.join(g, rel))}
        seen.append((name, here, cmd))
        if stdout_to: open(stdout_to, "w").write(own[int(k[-1]) - 1] if name == "export:own" else "an export\n")
        return (1 if k in fail or name in fail else 0), "error: %s does not build" % name, ("STOPPED", k) if k in stop or name in stop else None
    try: got = judge.trial_challenge(g, plan_, texts, exp, step, screen_code)
    except AssertionError as e: got = "raised: %s" % e
    return got, [s for s, _, _ in seen], seen, exp


got, order, seen, exp = steps()
ORDER = ["Problems.cut_t", "export:own", "Cuts.t.Library", "Cuts.t.Statements", "Problems.cut_t", "export:own", "export"]
said(got is None and order == ORDER, "steps: the control, the goal's own statements exported, the library, the statements, the challenge, those statements again, the export", " ".join(order))
said(seen[0][1] == seen[1][1] == {"Problems/cut_t.lean": p["control_text"].encode()}, "steps: the control is built, and the goal's own statements exported, with nothing of the proposal in the goal")
said(seen[2][1] == {"Cuts/t/Library.lean": LIB.encode()} and seen[3][1] == {"Cuts/t/Library.lean": LIB.encode(), "Cuts/t/Statements.lean": STM.encode()}, "steps: the library and the statements are written byte for byte, as Cuts/<id>/Library.lean and Cuts/<id>/Statements.lean",
     "and no challenge is in the goal while they build")
said(seen[4][1].get("Problems/cut_t.lean") == p["challenge_text"].encode() and all("Cuts/t.lean" not in here for _, here, _ in seen), "steps: the challenge is built over them, and the implication is never in the goal")
roots = lambda cmd: [x for x in cmd[cmd.index("--") + 1:] if x in HYPS + [CONCL, TH]]
said(roots(seen[1][2]) == roots(seen[5][2]) == ["G.a.Statement", "G.b.Statement"] and seen[1][2] == seen[5][2] and roots(seen[6][2]) == [TH], "steps: the goal's own statements are the parent's and those of the children that are problems of the goal",
     "and both exports of them are one command")
said(roots(steps(plan_=alone)[2][1][2]) == ["G.a.Statement"], "steps:   which is the parent's alone when every child is new")
said(os.listdir(os.path.dirname(exp)) == ["challenge.ndjson"], "steps: of the three exports only the challenge's is left", str(os.listdir(os.path.dirname(exp))))
said(steps(texts=dict(T, library=None))[1] == [x for x in ORDER if x != "Cuts.t.Library"], "steps: with no library, none is written or built")
got, order, _, exp = steps(own=("the goal's own\n", "something else\n"))
said(isinstance(got, tuple) and got[0] == "challenge_altered" and order == ORDER[:-1] and os.listdir(os.path.dirname(exp)) == [], "steps: the goal's own statements exported otherwise from the challenge is challenge_altered, and no challenge is exported",
     got[1][:60] if isinstance(got, tuple) else str(got)[:60])
got, order, _, exp = steps(fail={"export:own#2"})
said(isinstance(got, tuple) and got[0] == "challenge_altered" and order == ORDER[:-1] and os.listdir(os.path.dirname(exp)) == [], "steps: and so is a challenge from which they cannot be exported", got[1][:60] if isinstance(got, tuple) else str(got)[:60])
got, order, _, exp = steps(fail={"export:own#1"})
said(isinstance(got, str) and got.startswith("raised") and order == ORDER[:2] and os.listdir(os.path.dirname(exp)) == [], "steps: if they cannot be exported from the control, that is the goal's doing, and raises", str(got)[:60])
for label, kw, want in [("a library that does not build", dict(fail={"Cuts.t.Library"}), "statements_do_not_build"), ("statements that do not build", dict(fail={"Cuts.t.Statements"}), "statements_do_not_build"),
                        ("a challenge that does not build over them", dict(fail={"Problems.cut_t#2"}), "statements_do_not_build"), ("a challenge whose theorem cannot be exported", dict(fail={"export"}), "challenge_altered")]:
    got, order, _, exp = steps(**kw)
    said(isinstance(got, tuple) and got[0] == want and not os.path.exists(exp), "steps: %s is %s, and nothing is exported" % (label, want), "%s | after %s" % (got[1].split("\n")[0][:60], order[-1]))
said(steps(fail={"Cuts.t.Library"})[0][1].startswith("the library of the trial does not build\nerror:") and steps(fail={"Cuts.t.Statements"})[0][1].startswith("the statements of the trial do not build\nerror:")
     and steps(fail={"Problems.cut_t#2"})[0][1].startswith("the statements of the trial built, and the challenge that names them does not\nerror:"), "steps: the message says which of the three did not build, and then what Lean said")
got, order, _, _ = steps(fail={"Problems.cut_t#1"})
said(isinstance(got, str) and got.startswith("raised") and order == ["Problems.cut_t"], "steps: a control that does not build is the goal's doing: it raises, and nothing of the proposal is built", str(got)[:60])
for name in ("Cuts.t.Library", "Cuts.t.Statements", "Problems.cut_t#2", "export:own#2", "export"):
    got, order, _, exp = steps(stop={name})
    said(got == ("STOPPED", name if "#" in name else name + "#1") and os.listdir(os.path.dirname(exp)) == [], "steps: a limit of the caller's met at %s is handed back as the caller gave it" % name, "after %d steps" % len(order))
for name in ("Problems.cut_t#1", "export:own#1"):
    got, order, _, _ = steps(stop={name})
    said(isinstance(got, str) and got.startswith("raised"), "steps: a limit met at %s, before anything of the proposal is built, raises too" % name)
for d in judge.TAKEN_OUT:
    got, order, _, _ = steps(held=[d])
    said(isinstance(got, str) and got.startswith("raised") and d + "/" in got and order == [], "steps: a goal that still holds %s/ is not touched" % d, str(got)[8:70])
g = fresh(); os.symlink("elsewhere", os.path.join(g, "Proofs"))
said(refused(judge.trial_challenge, g, p, T, os.path.join(g, "x"), lambda cmd, stdout_to=None: (0, "", None)) is not None, "steps: nor one that holds a link under one of those names")
for label, change, word in [("a library with a notation", dict(library=b'notation "x" => 1\n'), "the library: line 1 holds `notation`"), ("statements with a notation", dict(statements=b'def x := 1\ninfixl:65 " + " => f\n'), "the statements: line 2 holds `infixl`"),
                            ("a library with a macro", dict(library=b'macro "x" : term => `(1)\n'), "the library: line 1 holds `macro`"), ("statements with hidden characters", dict(statements="def x​ := 1".encode()), "the statements: the file holds")]:
    got, order, _, _ = steps(texts=dict(T, **change))
    said(isinstance(got, tuple) and got[0] in ("runs_code", "hidden_characters") and got[1].startswith(word) and order == [], "steps: %s is refused by the screen before anything is built" % label, got[1][:50] if isinstance(got, tuple) else str(got)[:50])
    if got[0] == "runs_code": said(steps(texts=dict(T, **change), screen_code=False)[0] is None, "steps:   and with the screen off it is built")

# ---- the answer step of a trial, with stand-ins for the build, the export and the control group ----
def answer(raw=None, fail=(), late=(), export_of=None, cut=TRIAL, budget=60, own_differs=False):
    """build_answer for a trial. `fail` and `late` name the steps that exit with 1 or run out of time, `export_of`
    makes the export the challenge's stand-in writes, and with `own_differs` the goal's own statements are exported
    otherwise the second time. Returns (the report, the steps, whether the implication was in the goal at each, what
    is left in the output directory)."""
    global n
    n += 1; g = fresh(); out = os.path.join(tmp, "o%d" % n); seen = []
    def stand_in(cmd, goal_, timeout, stdout_to=None, watch=None):
        name = (("export:" if TH in cmd else "export-own:") + cmd[3]) if "leanexport" in cmd else cmd[-1]; k = "%s#%d" % (name, sum(1 for s, _ in seen if s == name) + 1); seen.append((name, os.path.exists(os.path.join(g, "Cuts/t.lean"))))
        if stdout_to: shutil.copy((export_of or exact)().write(), stdout_to)
        if stdout_to and own_differs and k == "export-own:Problems.cut_t#2": open(stdout_to, "a").write("{}\n")
        rc = None if name in late or k in late else 1 if name in fail or k in fail else 0
        return rc, "", "" if rc == 0 else "error: stand-in", 0.0
    keep = (judge.in_sandbox, judge.CGROUP); judge.in_sandbox, judge.CGROUP = stand_in, ""
    try: rep = judge.build_answer(g, "t", "cut_trial", bundle() if raw is None else raw, budget, out, cut=cut)
    except (judge.NotABundle,) + judge.GOAL_ERRORS as e: rep = {"state": "raised", "message": "%s: %s" % (type(e).__name__, e)}
    finally: judge.in_sandbox, judge.CGROUP = keep
    return rep, [s for s, _ in seen], [s for s, there in seen if there], sorted(os.listdir(out)) if os.path.isdir(out) else []


rep, order, with_it, left = answer()
said(rep["state"] == "exported" and order == ["Problems.cut_t", "export-own:Problems.cut_t", "Cuts.t.Library", "Cuts.t.Statements", "Problems.cut_t", "export-own:Problems.cut_t", "export:Problems.cut_t", "Cuts.t", "export:Cuts.t"], "answer step: it makes the trial's challenge as the challenge step does, then builds the implication and exports it",
     rep["state"])
said(with_it == ["Cuts.t", "export:Cuts.t"] and left == ["solution.ndjson"], "answer step: the implication is in the goal only once the challenge is made, and the challenge's export is not handed on", str(left))
said(rep["answer_sha256"] == judge.sha(bundle()) and rep["answer_kind"] == "cut_trial" and rep["theorem"] == TH, "answer step: its report names the bundle by its hash")
CASES = [("a library that does not build", dict(fail={"Cuts.t.Library"}), "statements_do_not_build", "Cuts.t.Library"), ("statements that do not build", dict(fail={"Cuts.t.Statements"}), "statements_do_not_build", "Cuts.t.Statements"),
         ("a challenge that does not build over them", dict(fail={"Problems.cut_t#2"}), "statements_do_not_build", "Problems.cut_t"), ("a challenge whose theorem cannot be exported", dict(fail={"export:Problems.cut_t"}), "challenge_altered", "export:Problems.cut_t"),
         ("a challenge whose theorem has another type in its export", dict(export_of=lambda: exact(concl="True")), "challenge_altered", "export:Problems.cut_t"),
         ("a challenge in which the goal's own statements are exported otherwise", dict(own_differs=True), "challenge_altered", "export-own:Problems.cut_t"),
         ("a challenge from which the goal's own statements cannot be exported", dict(fail={"export-own:Problems.cut_t#2"}), "challenge_altered", "export-own:Problems.cut_t"),
         ("a challenge from which they are not exported in time", dict(late={"export-own:Problems.cut_t#2"}), "timeout", "export-own:Problems.cut_t"),
         ("statements that are not built in time", dict(late={"Cuts.t.Statements"}), "timeout", "Cuts.t.Statements"), ("a challenge that is not exported in time", dict(late={"export:Problems.cut_t"}), "timeout", "export:Problems.cut_t"),
         ("an implication that does not build", dict(fail={"Cuts.t"}), "build_failed", "Cuts.t"), ("an implication that cannot be exported", dict(fail={"export:Cuts.t"}), "export_failed", "export:Cuts.t"),
         ("a library with a notation", dict(raw=bundle(library='notation "x" => 1\n')), "runs_code", None), ("statements with a notation", dict(raw=bundle(statements='postfix:max "!" => f\n')), "runs_code", None),
         ("a bundle larger than an answer may be", dict(raw=b" " * (judge.MAX_ANSWER + 1)), "too_large", None),
         ("an implication that does not declare the theorem", dict(raw=bundle(implication="theorem Other.t : True := trivial\n")), "theorem_missing", "export:Problems.cut_t"),
         ("an implication that would run code", dict(raw=bundle(implication=IMP + "#eval 1\n")), "runs_code", "export:Problems.cut_t")]
for label, kw, want, last in CASES:
    rep, order, with_it, left = answer(**kw)
    before = want not in ("build_failed", "export_failed")
    said((rep["state"], rep.get("reason_code")) == ("rejected", want) and (order[-1] if order else None) == last and left == [] and (with_it == [] if before else with_it[0] == "Cuts.t"),
         "answer step: %s is %s" % (label, want), "%s | %s" % (rep.get("reason_code") or rep["state"], rep.get("message", "").split("\n")[0][:50]))
rep, order, with_it, left = answer(raw=bundle(implication=IMP + 'local notation "x" => 1\n'))
said(rep["state"] == "exported", "answer step: an implication may hold a notation", rep.get("message", "")[:50])
rep, order, _, _ = answer(fail={"Problems.cut_t#1"})
said(rep["state"] == "raised" and order == ["Problems.cut_t"], "answer step: a control that does not build is not the proposal's doing, and raises", rep["message"][:60])
rep, order, _, left = answer(fail={"export-own:Problems.cut_t#1"})
said(rep["state"] == "raised" and order == ["Problems.cut_t", "export-own:Problems.cut_t"] and left == [], "answer step: nor are the goal's own statements that cannot be exported from the control", rep["message"][:60])
said(answer(raw=b"{")[0]["message"].startswith("NotABundle") and answer(raw=b"{")[1] == [], "answer step: what is no bundle is no rejection, and raises before anything is built")
said(answer(raw=b" " * (judge.MAX_ANSWER + 1))[1] == [] and answer(raw=bundle(library='notation "x" => 1\n'))[1] == [], "answer step: what the screen refuses is refused before anything is built")

# ---- whether a plan is the plan of the trial a run was asked for ----
small = lambda q: {k: q[k] for k in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "cut", "trial") if k in q}
said(judge.plan_is(small(p), "t", TRIAL), "plan of a trial: the plan the challenge step makes for the inputs is theirs")
for label, q in [("of another id", dict(small(p), problem="u")), ("of a cut and no trial", small(judge.plan(goal, "t", "cut", {"parent": "a", "children": ["b", "c"], "theorem": TH}))), ("with another parent", dict(small(p), cut=dict(TRIAL, parent="c"))),
                 ("with its children in another order", dict(small(p), cut=dict(TRIAL, children=["b", "n1"]))), ("with another theorem", dict(small(p), theorem="G.t")), ("that names no type", {k: v for k, v in small(p).items() if k != "trial"}),
                 ("with a hypothesis fewer", dict(small(p), trial={"hypotheses": HYPS[:1], "conclusion": CONCL})), ("with another name for the new child's statement", dict(small(p), trial={"hypotheses": ["N.Two.Statement", HYPS[1]], "conclusion": CONCL})),
                 ("with a hypothesis that is no name", dict(small(p), trial={"hypotheses": [HYPS[0], "G.b.Statement → True"], "conclusion": CONCL})), ("with no conclusion", dict(small(p), trial={"hypotheses": HYPS})),
                 ("whose type is a list", dict(small(p), trial=HYPS)), ("that is a list", [small(p)])]:
    said(not judge.plan_is(q, "t", TRIAL), "plan of a trial: not theirs is a plan " + label)

# ---- the verdict ----
INPUT = ["--kind", "cut_trial", "--problem", "t", "--cut-parent", "a", "--cut-children", "n1,b", "--cut-theorem", TH, "--new-children", json.dumps(NEW)]
REJ = lambda code: {"state": "rejected", "reason_code": code, "message": "the answer job's words", "answer_sha256": "a" * 64}
EXPORTED = {"state": "exported", "answer_sha256": "a" * 64, "export_bytes": 10, "seconds": 1.0}


def verdict(report, export=None, plan_=None, jobs="challenge=success,answer=success", options=INPUT, controls=True, break_export=False, sha="a" * 64):
    """The verdict step, with the controls and Lean's judge replaced by stand-ins. `export` is the challenge's export,
    or None for a challenge job that handed on none. Returns (the verdict, how often the judge was asked)."""
    d = tempfile.mkdtemp(dir=tmp); ch = os.path.join(d, "challenge.ndjson"); asked = []
    if export is not None: shutil.copy(export, ch)
    fp = judge.sha_file(ch) if export is not None else ""
    if break_export: open(ch, "a").write("{}\n")
    json.dump(dict(small(plan_ or p), fingerprint=fp), open(os.path.join(d, "plan.json"), "w"))
    if report is not None: json.dump(report, open(os.path.join(d, "answer.json"), "w"))
    if isinstance(report, dict) and report.get("state") == "exported": open(os.path.join(d, "solution.ndjson"), "w").write("an export\n")
    keep = (judge.controls, judge.judge_exports, sys.argv); out = io.StringIO()
    judge.controls = lambda after=False: (controls, {})
    judge.judge_exports = lambda *a: (asked.append(a), ("accepted", "accepted", judge.OK_LINE, 1.0, "", []))[1]
    sys.argv = ["judge.py", "verdict", "--plan", os.path.join(d, "plan.json"), "--fingerprint", fp, "--challenge", ch, "--answer-dir", d, "--jobs", jobs, "--answer-sha256", sha] + list(options)
    try:
        with contextlib.redirect_stdout(out): judge.main()
    except Exception as e: return {"outcome": "NO VERDICT", "reason_code": "%s: %s" % (type(e).__name__, e)}, len(asked)   # noqa: BLE001 - a step that raises has given no verdict
    finally: judge.controls, judge.judge_exports, sys.argv = keep
    return json.loads(out.getvalue()), len(asked)


got = lambda V: (V.get("outcome"), V.get("reason_code"), V.get("fault_kind"), V.get("decided_by"))
GOOD_EXPORT = exact().write(); BAD_EXPORT = other(lambda x: x.declare(TH, x.arrows(HYPS, "True")))
V, asked = verdict(EXPORTED, GOOD_EXPORT)
said(got(V) == ("accepted", "accepted", None, "verdict job") and asked == 1, "verdict: the expected type in the challenge's export, and the two exports go to the judge", "%s, the judge asked %d time" % (V.get("outcome"), asked))
said(V.get("answer_kind") == "cut_trial" and V.get("problem") == "t" and V.get("theorem") == TH and V.get("cut") == TRIAL and V.get("fingerprint") == judge.sha_file(GOOD_EXPORT), "verdict:   and it says which cut it tried: the parent, the children, the theorem and the new children", json.dumps(V["cut"])[:60])
V, asked = verdict(EXPORTED, BAD_EXPORT)
said(got(V) == ("rejected", "challenge_altered", None, "verdict job") and asked == 0, "verdict: another type in the challenge's export is challenge_altered, and the judge is never asked", str(V.get("message"))[:70])
for code in ("build_failed", "statements_do_not_build", "runs_code"):
    V, asked = verdict(REJ(code), BAD_EXPORT)
    said(got(V) == ("rejected", "challenge_altered", None, "verdict job") and asked == 0, "verdict:   and so it is whatever the answer job found: %s" % code)
V, asked = verdict(REJ("challenge_altered"), GOOD_EXPORT)
said(got(V) == ("rejected", "challenge_altered", None, "answer job"), "verdict: the answer job's word that its own challenge had another type is a rejection too")
for code in ("statements_do_not_build", "build_failed", "runs_code", "timeout"):
    V, asked = verdict(REJ(code), GOOD_EXPORT)
    said(got(V) == ("rejected", code, None, "answer job") and asked == 0, "verdict: with the expected type, the answer job's %s stands" % code)
# A challenge job that did not finish. For a trial the answer job's rejection is believed; for anything else it is a fault, as it was.
for jobs in ("challenge=failure,answer=success", "challenge=cancelled,answer=success"):
    for code in ("statements_do_not_build", "runs_code", "too_large", "timeout", "resource_limit", "challenge_altered", "build_failed"):
        V, asked = verdict(REJ(code), None, jobs=jobs)
        said(got(V) == ("rejected", code, None, "answer job") and asked == 0 and V.get("cut") == TRIAL and (V.get("problem"), V.get("answer_kind"), V.get("theorem"), V.get("fingerprint", 0)) == ("t", "cut_trial", TH, None),
             "verdict: a trial whose challenge job ended as `%s` and whose answer job found %s is rejected for it" % (jobs.split(",")[0].split("=")[1], code))
FAULT = ("fault", "challenge_job", "machine", None)
for label, report, jobs, options in [
    ("a trial whose answer job exported", EXPORTED, "challenge=failure,answer=success", INPUT), ("a trial whose answer job did not finish either", REJ("runs_code"), "challenge=failure,answer=failure", INPUT),
    ("a trial whose answer job left no report", None, "challenge=failure,answer=success", INPUT), ("a trial whose answer job reported a fault", {"state": "fault", "reason_code": "controls"}, "challenge=failure,answer=success", INPUT),
    ("a trial whose answer job gave a reason of its own", REJ("because"), "challenge=failure,answer=success", INPUT), ("a trial whose answer job's report is a list", ["rejected"], "challenge=failure,answer=success", INPUT),
    ("a trial whose inputs cannot be read", REJ("runs_code"), "challenge=failure,answer=success", INPUT[:-1] + ["{}"]),
    ("a cut that is given", REJ("build_failed"), "challenge=failure,answer=success", ["--kind", "cut", "--problem", "t", "--cut-parent", "a", "--cut-children", "b,c", "--cut-theorem", TH]),
    ("a proof", REJ("build_failed"), "challenge=failure,answer=success", ["--kind", "proof", "--problem", "a"]), ("a run that names no kind", REJ("statements_do_not_build"), "challenge=failure,answer=success", [])]:
    V, asked = verdict(report, None, jobs=jobs, options=options)
    said(got(V) == FAULT and "cut" not in V and asked == 0, "verdict: a challenge job that did not finish is a fault for " + label, "%s %s" % (V["outcome"], V["reason_code"]))
V, _ = verdict(REJ("statements_do_not_build"), None, jobs="challenge=failure,answer=success", sha="b" * 64)
said(got(V) == ("fault", "answer_hash", "answer_side", None), "verdict: a trial's rejection by an answer job that built another bundle is a fault")
V, _ = verdict(REJ("statements_do_not_build"), None, jobs="challenge=failure,answer=success", controls=False)
said(got(V) == ("fault", "controls", "machine", None), "verdict: and no trial is rejected on a machine whose controls fail")
V, asked = verdict(EXPORTED, BAD_EXPORT, controls=False)
said(got(V) == ("fault", "controls", "machine", None) and asked == 0, "verdict:   whatever the challenge's export holds")
# The plan is the challenge job's. A trial's must be the plan of the trial the run was asked for, and nothing else may come with one.
CUT_PLAN = judge.plan(goal, "t", "cut", {"parent": "a", "children": ["b", "c"], "theorem": TH}); CUT_OPTIONS = ["--kind", "cut", "--problem", "t", "--cut-parent", "a", "--cut-children", "b,c", "--cut-theorem", TH]
STRANGE = ("fault", "challenge_plan", "tampering", None)
for label, plan_, options in [("a trial that comes with a cut's plan", CUT_PLAN, INPUT), ("a cut that comes with a trial's plan", p, CUT_OPTIONS), ("a run that names no kind and comes with a trial's plan", p, []),
                              ("a trial whose plan names no type", {k: v for k, v in p.items() if k != "trial"}, INPUT), ("a trial whose plan gives the new child another statement", dict(p, trial={"hypotheses": ["True", HYPS[1]], "conclusion": CONCL}), INPUT),
                              ("a trial whose plan is another trial's", judge.plan(goal, "t", "cut_trial", dict(TRIAL, children=["b", "n1"])), INPUT), ("a trial whose plan has a hypothesis fewer", dict(p, trial={"hypotheses": HYPS[:1], "conclusion": CONCL}), INPUT),
                              ("a trial whose inputs cannot be read", p, INPUT[:-1] + ["{}"])]:
    for report in (EXPORTED, REJ("build_failed")):
        V, asked = verdict(report, GOOD_EXPORT, plan_=plan_, options=options)
        said(got(V) == STRANGE and asked == 0, "verdict: %s is a fault, with the answer job's %s" % (label, report.get("reason_code") or "export"), "%s %s" % (V["outcome"], V["reason_code"]))
V, asked = verdict(EXPORTED, GOOD_EXPORT, break_export=True)
said(got(V) == ("fault", "challenge_export", "tampering", None) and asked == 0, "verdict: a trial's export that is not the one the challenge job made is a fault, as any is")
V, asked = verdict(EXPORTED, GOOD_EXPORT, plan_=CUT_PLAN, options=CUT_OPTIONS)
said(got(V) == ("accepted", "accepted", None, "verdict job") and asked == 1 and V.get("cut") == {"parent": "a", "children": ["b", "c"], "theorem": TH}, "verdict: a cut that is given is judged as it was, and no type is asked of its export")
V, asked = verdict(EXPORTED, BAD_EXPORT, plan_=judge.plan(goal, "a", "proof"), options=["--kind", "proof", "--problem", "a"])
said(got(V) == ("accepted", "accepted", None, "verdict job") and asked == 1 and "cut" not in V, "verdict: nor of a proof's")
V, asked = verdict(EXPORTED, BAD_EXPORT, plan_=judge.plan(goal, "a", "proof"), options=[])
said(got(V) == ("accepted", "accepted", None, "verdict job") and asked == 1, "verdict: and a run that names no kind, with a plan that is no trial's, is judged as it was")

# ---- the command line ----
src = open(os.path.join(HERE, "judge.py"), encoding="utf-8").read()
said(src.count("cut=given()") == 2 and src.count("trial = given()") == 1, "command line: the challenge step, the answer step and the verdict step all read the four options through one reader")
bf = os.path.join(tmp, "bundle.json"); open(bf, "wb").write(bundle())
run = lambda *more: subprocess.run([sys.executable, os.path.join(HERE, "judge.py"), "challenge", "--goal", goal, "--problem", "t", "--kind", "cut_trial", "--out", os.path.join(tmp, "never"), "--cut-parent", "a", "--cut-children", "n1,b",
                                    "--cut-theorem", TH, "--new-children", json.dumps(NEW)] + list(more), capture_output=True, text=True, env={"PATH": os.environ["PATH"]})
r = run("--bundle", bf, "--answer-sha256", "b" * 64)
said(r.returncode != 0 and "the fetched bundle is not the one that was named" in r.stderr and not os.path.exists(os.path.join(tmp, "never")), "command line: the challenge step stops at a bundle that is not the one named, before it builds anything")
r = run("--bundle", os.path.join(tmp, "no-such-file"))
said(r.returncode != 0 and not os.path.exists(os.path.join(tmp, "never")), "command line: and at a trial that comes with no bundle")
r = subprocess.run([sys.executable, os.path.join(HERE, "judge.py"), "challenge", "--goal", goal, "--problem", "t", "--kind", "cut", "--out", os.path.join(tmp, "never"), "--cut-parent", "a", "--cut-children", "b,c", "--cut-theorem", TH,
                    "--new-children", json.dumps(NEW)], capture_output=True, text=True, env={"PATH": os.environ["PATH"]})
said(r.returncode != 0 and "new children are given only with a trial" in r.stderr, "command line: new children beside a cut that is no trial stop the challenge step")

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
