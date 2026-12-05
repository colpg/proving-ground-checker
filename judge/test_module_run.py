"""test_module_run.py --goal DIR

Runs the fingerprints step of a goal check for real, on copies of the fixture goal whose problems are stated in
three modules: the goal's statements module, one below it (`halves`) and one below that (`quarters`). It checks that:

  - every problem, every negation and every cut gets a fingerprint, and each challenge file imports the module
    its problem's manifest names, a cut's the modules of its parent and its children;
  - in a copy of the goal that has only the statements module and its three problems, those problems get the
    same fingerprints: what the modules below hold does not reach a challenge that does not import them;
  - a change to a definition in `halves` changes the fingerprints of the problems that rest on it, there and in
    `quarters`, and of the cuts that name one of them, and no other fingerprint;
  - a text added at the end of `halves` that redefines nothing changes no fingerprint at all;
  - a problem whose manifest loses its `module`, or names the statements module where its statement is not, fails
    the goal: the challenge does not build;
  - a problem whose manifest names a module further down, which imports the one that declares its statement, keeps
    its fingerprint, and the cuts that name it get another: their challenges import another list of modules;
  - a manifest that names a module outside the statements module fails the goal before anything is built.

Runs `lake` and `bwrap`, and writes copies of the goal into a temporary directory that it removes. It is meant for
a machine that is thrown away afterwards; PG_JUDGE_NO_SANDBOX=1 runs it without a sandbox, on a goal one wrote
oneself.
Run it with: python3 judge/test_module_run.py --goal fixtures/module-goal"""
import argparse, os, re, shutil, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import goal_check as G  # noqa: E402

ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False); ap.add_argument("--goal", required=True)
A = ap.parse_args(); SOURCE = os.path.abspath(A.goal); tmp = tempfile.mkdtemp(prefix="pg-module-run-"); wrong = 0; n = 0
BASE, HALVES, QUARTERS = ("root", "plain", "wrong"), ("low", "high", "odd"), ("low_a", "low_b")
CUTS = ("root_by_halves", "low_by_quarters", "root_by_plain_high")


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-92s %s" % ("ok" if good else "WRONG", label, note), flush=True)


def copy(change=None):
    """A copy of the goal with no answer and nothing built in it, as the fingerprints step is given it."""
    global n
    n += 1; d = os.path.join(tmp, "g%d" % n)
    shutil.copytree(SOURCE, d, symlinks=True, ignore=shutil.ignore_patterns(".lake", ".git", "Proofs", "Cuts", "Problems"))
    if change: change(d)
    return d


def edit(rel, old, new):
    def change(d):
        p = os.path.join(d, rel); s = open(p, encoding="utf-8").read()
        assert s.count(old) == 1, "%s does not hold %r once" % (rel, old)
        open(p, "w", encoding="utf-8").write(s.replace(old, new))
    return change


flat = lambda F: dict([(k, v) for k, v in F["fingerprints"].items()] + [(k + "_neg", v) for k, v in F["negation_fingerprints"].items()] + [("cut " + k, v) for k, v in F["cut_fingerprints"].items()])
moved = lambda a, b: sorted(k for k in a if a[k] != b.get(k))

# ---- the goal as it is ----
g = copy(); F = G.fingerprints(g, 1500); whole = flat(F)
want = sorted(list(BASE + HALVES + QUARTERS) + ["wrong_neg", "odd_neg"] + ["cut " + c for c in CUTS])
said(F["state"] == "passed" and sorted(whole) == want, "the goal passes, with a fingerprint for each of 8 problems, 2 negations and 3 cuts", "%s %s" % (F["state"], F["message"][:80]))
head = lambda rel: re.findall(r"^import (\S+)$", open(os.path.join(g, "Problems", rel + ".lean"), encoding="utf-8").read(), re.M)
IMPORTS = {"root": ["Modular.Statements"], "wrong_neg": ["Modular.Statements"], "high": ["Modular.Statements.halves"], "odd_neg": ["Modular.Statements.halves"], "low_b": ["Modular.Statements.quarters"],
           "cut_root_by_halves": ["Modular.Statements", "Modular.Statements.halves"], "cut_low_by_quarters": ["Modular.Statements.halves", "Modular.Statements.quarters"],
           "cut_root_by_plain_high": ["Modular.Statements", "Modular.Statements.halves"]}
got = {k: head(k) for k in IMPORTS} if F["state"] == "passed" else {}
said(got == IMPORTS, "each challenge imports the module of its problem, a cut's those of its parent and its children", "" if got == IMPORTS else str({k: v for k, v in got.items() if v != IMPORTS[k]})[:120])
said(len(set(whole.values())) == len(whole), "no two of them have the same fingerprint")


# ---- the statements module alone ----
def alone(d):
    shutil.rmtree(os.path.join(d, "Modular", "Statements"))
    for i in HALVES + QUARTERS: os.unlink(os.path.join(d, "proving-ground", "problems", i + ".toml"))
    shutil.rmtree(os.path.join(d, "proving-ground", "cuts"))


F = G.fingerprints(copy(alone), 1500); small = flat(F)
said(F["state"] == "passed" and sorted(small) == ["plain", "root", "wrong", "wrong_neg"], "a copy with the statements module alone passes, with its three problems and one negation", F["message"][:80])
said(small and all(whole.get(k) == v for k, v in small.items()), "   and each has the fingerprint it has in the whole goal: the modules below reach no challenge that does not import them")

# ---- a definition of `halves` changed ----
F = G.fingerprints(copy(edit("Modular/Statements/halves.lean", "def between (a b : Nat) : Nat := below b - below a", "def between (a b : Nat) : Nat := below b - below a + 0")), 1500); other = flat(F)
RESTS = ["cut low_by_quarters", "cut root_by_halves", "cut root_by_plain_high", "high", "low_b", "odd", "odd_neg"]
said(F["state"] == "passed" and moved(whole, other) == RESTS, "a definition changed in `halves`: the fingerprints that move are those of the statements that rest on it, and of the cuts that name one",
     "" if moved(whole, other) == RESTS else "moved: %s" % moved(whole, other))

# ---- text added at the end of `halves` ----
F = G.fingerprints(copy(edit("Modular/Statements/halves.lean", "\nend Modular\n", "\ndef unused : Nat := 7\n\nabbrev later.Statement : Prop := unused = 7\n\nend Modular\n")), 1500); grown = flat(F)
said(F["state"] == "passed" and moved(whole, grown) == [], "a definition and a statement added at the end of `halves`: no fingerprint moves", "" if not moved(whole, grown) else "moved: %s" % moved(whole, grown))

# ---- a module that does not declare the statement ----
for label, change in [("a problem of `halves` whose manifest names no module", edit("proving-ground/problems/high.toml", 'module = "Modular.Statements.halves"\n', "")),
                      ("a problem of `halves` whose manifest names the statements module", edit("proving-ground/problems/high.toml", '"Modular.Statements.halves"', '"Modular.Statements"')),
                      ("a problem of `quarters` whose manifest names `halves`", edit("proving-ground/problems/low_a.toml", '"Modular.Statements.quarters"', '"Modular.Statements.halves"')),
                      ("a problem whose manifest names a module the goal does not have", edit("proving-ground/problems/high.toml", '"Modular.Statements.halves"', '"Modular.Statements.thirds"'))]:
    F = G.fingerprints(copy(change), 1500)
    said(F["state"] == "failed" and F["reason_code"] == "challenge_does_not_build" and not flat(F), label + ": the goal fails, and gives no fingerprint", "%s %s" % (F["state"], F["reason_code"]))
F = G.fingerprints(copy(edit("proving-ground/problems/low.toml", '"Modular.Statements.halves"', '"Modular.Statements.quarters"')), 1500); deeper = flat(F)
# Its own challenge has one import line as before, and reaches what it reached. The challenges of the two cuts that
# name it have another list of imports, so another text: and a challenge's export holds the line its theorem stands on.
said(F["state"] == "passed" and moved(whole, deeper) == ["cut low_by_quarters", "cut root_by_halves"],
     "a problem of `halves` whose manifest names `quarters`, which imports `halves`: the goal passes, the problem keeps its fingerprint, and the two cuts that name it get another",
     "%s; moved: %s" % (F["state"], moved(whole, deeper)))

# ---- a module outside the statements module ----
for label, value in [("an answer", "Proofs.high"), ("the library's root", "Modular"), ("a name that only begins as the statements module does", "Modular.Statementshalves")]:
    d = copy(edit("proving-ground/problems/high.toml", '"Modular.Statements.halves"', '"%s"' % value)); F = G.fingerprints(d, 1500)
    said(F["state"] == "failed" and F["reason_code"] == "manifest_unreadable" and not flat(F) and not os.path.exists(os.path.join(d, "Problems")) and not os.path.exists(os.path.join(d, ".lake", "build")),
         "a manifest whose module is %s: the goal fails before anything is written or built" % label, "%s %s" % (F["state"], F["reason_code"]))

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong); sys.exit(1 if wrong else 0)
