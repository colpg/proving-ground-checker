"""Checks the hygiene rule: what a file holds that stands in place of a proof and that the target does not rest on.

The rule decides nothing. Lean's judge reads the axiom closure of the target, so an axiom, a `sorry`, an `admit`, a
`native_decide` or an `unsafe` declaration the target never touches is invisible to it, and the answer is accepted,
rightly. This rule names those declarations in the answer job's report so that a claim that an answer holds no axiom
is a claim about its text, and so that a reviewer of the file sees an extra declaration.

Held to four things: what it finds in a text, how it reads the target's closure from an export — on the format the
exporter really writes, and on the first lines of a real export kept in `fixtures/export/` — that nothing is claimed
when the closure cannot be read, and that it finds nothing in the goal's own honest answers. Run it with:
python3 judge/test_hygiene.py"""
import json, os, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from judge import HYGIENE, export_names, hanging  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
wrong = 0
def say(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-64s %s" % ("ok" if good else "WRONG", label, note))


def an_export(names, axioms=()):
    """A small export in the format lean4export writes: a name is a part after the name before it, and a part is a
    string or a number written as `num`. Names are numbered by a counter of their own; a name with a numeric part, such
    as `_private.0.f`, is written the way the exporter writes it."""
    inside, lines = [""], []
    def number(name):
        pre = 0; whole = ""
        for part in name.split("."):
            whole = part if not whole else whole + "." + part
            if whole in inside: pre = inside.index(whole); continue
            inside.append(whole)
            lines.append({"in": len(lines) + 1, **({"num": {"pre": pre, "i": int(part)}} if part.isdigit() else {"str": {"pre": pre, "str": part}})})
            pre = inside.index(whole)
        return pre
    body = [{"thm": {"name": number(name), "levelParams": [], "type": 0, "value": 0}} for name in names]
    body += [{"axiom": {"name": number(name), "levelParams": [], "type": 0}} for name in axioms]
    return "".join(json.dumps(x) + "\n" for x in lines + body)


work = tempfile.mkdtemp(prefix="pg-hyg-")
path = os.path.join(work, "solution.ndjson")
WRITTEN = "Bounty.target Bounty.helper Bounty.two_values_ordered sorryAx _private.0.f"
open(path, "w", encoding="utf-8").write('{"meta":{"format":{"version":"3.1.0"}}}\n' + an_export(WRITTEN.split()))
names = export_names(path)
say(names == set(WRITTEN.split()), "every declared name is read, a part of a name joined with '.'", sorted(names or ()))
say("_private.0.f" in (names or ()), "a name with a numeric part is read as the exporter writes it")
# The real format, on the first lines of a real export of the goal template: a reader that assumed a string part, or
# that numbered names by the line they stand on, passes a made-up export and fails this one.
real = export_names(os.path.join(ROOT, "fixtures", "export", "xor2_le_4.ndjson"))
say(real == {"Eq", "Eq.refl", "Eq.rec"}, "a recorded real export is read, its names from where the export puts them", sorted(real or ()))
for bad in ("", "{not json\n"):
    p = os.path.join(work, "bad%d.ndjson" % len(bad)); open(p, "w", encoding="utf-8").write(bad)
    say(export_names(p) is None, "%r is read as no export at all" % bad[:12])

# What the rule finds in a text, and what the target's closure makes of it. `names` is what the export declares: a
# thing whose name is among them is in the target's closure, and Lean's judge refuses it on its own.
CASES = [
    # text, closure, rules expected
    ("axiom spare : ∀ n : Nat, n = n\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    ("private axiom spare : True\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    ("axiom Bounty.spare : True\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    ("namespace Bounty\naxiom spare : True\nend Bounty\n", {"Bounty.target", "Bounty.spare"}, []),
    ("axiom spare : True\n", {"spare"}, []),
    ("theorem t : True := by sorry\n", {"Bounty.target"}, ["unused_sorry"]),
    ("theorem t : True := by admit\n", {"Bounty.target"}, ["unused_admit"]),
    ("theorem t : 2 + 2 = 4 := by native_decide\n", {"Bounty.target"}, ["unused_native_decide"]),
    ("unsafe def helper : Nat := 0\n", {"Bounty.target"}, ["unused_unsafe_declaration"]),
    ("unsafe def helper : Nat := 0\n", {"Bounty.target", "helper"}, []),
    # A declaration is matched where a declaration begins, and the other three wherever their word stands, as the
    # screen reads a file: a comment can hide no declaration, and a word in a comment costs a reworded comment.
    ("-- an axiom, a sorry and an admit in a comment\n", {"Bounty.target"}, ["unused_sorry", "unused_admit"]),
    ("theorem t : 2 + 2 = 4 := by decide\n", {"Bounty.target"}, []),
    # a used `sorry` is in the closure, and the judge's own refusal names it: the rule stays quiet
    ("theorem t : True := by sorry\n", {"Bounty.target", "sorryAx"}, []),
    ("import Example.Statements\n\ntheorem Example.xor2_le_4 : Example.xor2_le_4.Statement :=\n  ⟨[⟨.or, 0, 1⟩], 5, by decide⟩\n", {"Bounty.target"}, []),
]
for text, closure, want in CASES:
    got = [h["rule"] for h in hanging(text, closure)]
    say(got == want, "%-58s %s" % (repr(text)[:58], got), "" if got == want else "wanted %s" % want)
hit = hanging("import X\n\naxiom spare : ∀ n : Nat, n = n\n", {"Bounty.target"})[0]
say(hit["line"] == 3 and hit["name"] == "spare" and hit["text"].startswith("axiom spare"),
    "a hit says its line, its name and its text", hit)
# A closure that cannot be read is no closure: the rule claims nothing, since a rule that decides nothing must not say
# an axiom is unused when it cannot see whether it is. The corpus entry `hanging_axiom.lean` is what catches a reader
# that stops reading exports at all.
say(hanging("axiom spare : True\n", None) == [], "with no export nothing is claimed")
say(sorted(r for r, _, _ in HYGIENE) == sorted(["unused_axiom_declaration", "unused_unsafe_declaration", "unused_sorry", "unused_admit", "unused_native_decide"]),
    "the five rules are the five a report may name")
# The goal's own honest answers hold none of it: the rule changes no finding the corpus already has.
goal = os.path.join(ROOT, "goal")
if os.path.isdir(goal):
    found = {}
    for sub in ("Proofs", "Cuts"):
        for root, _, files in os.walk(os.path.join(goal, sub)):
            for f in files:
                if f.endswith(".lean"):
                    p = os.path.join(root, f)
                    if hanging(open(p, encoding="utf-8").read(), set()): found[os.path.relpath(p, goal)] = True
    say(not found, "no honest answer of the goal template is flagged", sorted(found) or "")
else:
    print("skip  the goal template is not here: its honest answers are not read")
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
