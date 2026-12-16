"""Checks the hygiene rule: what a file holds that stands in place of a proof and that the target does not rest on.

The rule decides nothing. Lean's judge reads the axiom closure of the target, so an axiom, a `sorry`, an `admit` or a
`native_decide` the target never touches is invisible to it, and the answer is accepted, rightly. This rule names
those declarations in the answer job's report so that a claim that an answer holds no axiom is a claim about its
text, and so that a reviewer of the file sees an extra declaration. An `unsafe` declaration is not one of them: the
screen refuses the word before the rule sees the file.

Held to five things: what it finds in a text, that a declaration is looked for by its full name so that a name in a
namespace cannot stand in for it, how it reads the target's closure from an export — on the format the exporter really
writes, and on the first lines of a real export kept in `fixtures/export/` — that nothing is claimed when the closure
cannot be read or is too large to read, and that it finds nothing in the goal's own honest answers. Run it with:
python3 judge/test_hygiene.py"""
import json, os, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import judge  # noqa: E402
from judge import HYGIENE, export_names, findings, hanging, screen  # noqa: E402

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
# thing whose name is among them is in the target's closure, and Lean's judge refuses it on its own. A declaration is
# looked for by its full name, the namespaces its line stands in and its own name, so a name that merely ends in the
# same part is another constant and cannot stand in for it: before this was so, `B.spare` in the closure hid a
# declaration of `spare` in the namespace `A`, and the rule said nothing of an axiom it had never seen used.
CASES = [
    # text, closure, rules expected
    ("axiom spare : ∀ n : Nat, n = n\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    ("private axiom spare : True\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    ("axiom Bounty.spare : True\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    ("namespace Bounty\naxiom spare : True\nend Bounty\n", {"Bounty.target", "Bounty.spare"}, []),
    ("axiom spare : True\n", {"spare"}, []),
    ("namespace A\naxiom spare : True\nend A\n", {"B.spare"}, ["unused_axiom_declaration"]),
    # Lean allows a prime inside an identifier: `x'y'` is one name, not a name and a character literal, so a
    # declaration under it must still be named in full.
    ("namespace x'y'\naxiom spare : True\nend x'y'\n", {"x'y'.spare"}, []),
    ("axiom spare : True\n", {"Foo.spare"}, ["unused_axiom_declaration"]),
    ("namespace A\naxiom spare : True\nend A\n", {"A.spare"}, []),
    ("namespace A.B\naxiom spare : True\nend A.B\n", {"A.B.spare"}, []),
    ("namespace A.B\naxiom spare : True\nend A.B\n", {"B.spare"}, ["unused_axiom_declaration"]),
    ("namespace A\nnamespace B\naxiom spare : True\nend B\nend A\n", {"A.B.spare"}, []),
    ("section A\naxiom spare : True\nend A\n", {"spare"}, []),
    ("axiom _root_.spare : True\n", {"spare"}, []),
    ("namespace A\naxiom _root_.spare : True\nend A\n", {"spare"}, []),
    # The text's blocks cannot be placed, so a declaration's full name is not known: the rule names nothing rather
    # than name a declaration it cannot place. These are texts Lean refuses, but the rule reads raw text.
    ("end\naxiom spare : True\n", {"Bounty.target"}, []),
    ("end B\nnamespace A\naxiom spare : True\nend A\n", {"Bounty.target"}, []),
    ("namespace A\nend B\naxiom spare : True\n", {"Bounty.target"}, []),
    # A namespace left open is no error: Lean accepts it to the end of the file, and its declarations keep the name.
    ("namespace A\naxiom spare : True\n", {"Bounty.target"}, ["unused_axiom_declaration"]),
    # Lean's shorthand for a dotted namespace: `namespace A.B` opens `A` then `B`, and an `end` closes one level for
    # each part of its own name, so `end B` leaves `A` open and `end A.B` closes both. This compiles on Lean 4.36.
    ("namespace A.B\naxiom spare : True\ntheorem t : True := trivial\nend B\n", {"A.B.t"}, ["unused_axiom_declaration"]),
    ("namespace A.B\naxiom spare : True\ntheorem t : True := trivial\nend B\n", {"A.B.t", "A.B.spare"}, []),
    ("namespace A.B\naxiom spare : True\ntheorem t : True := trivial\nend A.B\n", {"A.B.t"}, ["unused_axiom_declaration"]),
    ("namespace A\nnamespace B.C\naxiom spare : True\nend B.C\nend A\n", {"A.B.C.spare"}, []),
    ("namespace A\nnamespace B.C\naxiom spare : True\nend B.C\nend A\n", {"A.B.t"}, ["unused_axiom_declaration"]),
    # A `private` declaration is not exported under its own name: Lean mangles it to
    # `_private.<module>.<index>.<name>`, as `_private.Example.Probe.0.A.hidden` below was read from a real export of
    # the goal template's own toolchain. A private declaration that IS in the closure must not be named, and one that
    # is not must be: this is the case the exact lookup alone got wrong.
    ("namespace A\n\nprivate axiom hidden : True\n\ntheorem uses_hidden : True := hidden\nend A\n",
     {"A.uses_hidden", "_private.Example.Probe.0.A.hidden"}, []),
    ("namespace A\nprivate axiom hidden : True\nend A\n", {"A.other"}, ["unused_axiom_declaration"]),
    ("private axiom hidden : True\n", {"_private.Example.Probe.0.hidden"}, []),
    ("private axiom hidden : True\n", {"A.hidden"}, ["unused_axiom_declaration"]),
    # A `namespace`, a `section` or an `end` inside a comment or a string is not one: Lean reads it as text, so the
    # rule must not put a declaration under a name Lean never gave it. The rule's own scan still reads comments, since
    # a word in a comment is a word a reader of the file sees, but the reader of what the blocks are reads what Lean
    # reads as a command. These cases all reported `Foo.spare` before the reader skipped comments.
    ("/-\nnamespace Foo\n-/\naxiom spare : True\n", {"spare"}, []),
    ("/--\nnamespace Foo\n-/\naxiom spare : True\n", {"spare"}, []),
    ("/- a /- b\nnamespace Foo\n-/ -/\naxiom spare : True\n", {"spare"}, []),
    ('def s : String := "\nnamespace Foo"\naxiom spare : True\n', {"spare"}, []),
    ("def c : Char := '\"'\naxiom spare : True\n", {"spare"}, []),
    ("/-\nnamespace Foo\n-/\naxiom spare : True\n", {"Foo.target"}, ["unused_axiom_declaration"]),
    # a comment cannot close a namespace either
    ("namespace A\naxiom spare : True\n/-\nend A\n-/\naxiom other : True\n", {"A.other"}, ["unused_axiom_declaration"]),
    # a block comment left open puts the rest of the file inside it, and then the blocks cannot be read at all
    ("/- nothing closes\nnamespace A\naxiom spare : True\n", {"Bounty.target"}, []),
    # a public name that merely ends in the same part is not the private one
    ("namespace A\nprivate axiom hidden : True\nend A\n", {"B.A.hidden"}, ["unused_axiom_declaration"]),
    # and the mangling of another declaration's private name is not this one either: the module is not in the text, so
    # the part after it and after the numeric index has to be the declaration's own full name, and no smaller ending.
    ("private axiom spare : True\n", {"_private.Proofs.xor2_le_4.0.B.spare"}, ["unused_axiom_declaration"]),
    ("namespace A\nprivate axiom spare : True\nend A\n", {"_private.Proofs.xor2_le_4.0.B.spare"},
     ["unused_axiom_declaration"]),
    ("private axiom spare : True\n", {"_private.Proofs.xor2_le_4.0.A.spare"}, ["unused_axiom_declaration"]),
    ("private axiom spare : True\n", {"B.spare"}, ["unused_axiom_declaration"]),
    ("theorem t : True := by sorry\n", {"Bounty.target"}, ["unused_sorry"]),
    ("theorem t : True := by admit\n", {"Bounty.target"}, ["unused_admit"]),
    ("theorem t : 2 + 2 = 4 := by native_decide\n", {"Bounty.target"}, ["unused_native_decide"]),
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
hit = hanging("namespace Bounty\n\ntheorem t : 1 = 1 := by decide\naxiom spare : True\nend Bounty\n", {"Bounty.target"})[0]
say(hit["name"] == "Bounty.spare" and hit["line"] == 4, "a hit inside a namespace says the full name", hit)
# A closure that cannot be read is no closure: the rule claims nothing, since a rule that decides nothing must not say
# an axiom is unused when it cannot see whether it is. The corpus entry `hanging_axiom.lean` is what catches a reader
# that stops reading exports at all.
say(hanging("axiom spare : True\n", None) == [], "with no export nothing is claimed")
say([r for r, _, _ in HYGIENE] == ["unused_axiom_declaration", "unused_sorry", "unused_admit", "unused_native_decide"],
    "the four rules are the four a report may name")
# `unsafe` is not one of them, and cannot be: the screen refuses the word everywhere in a file it reads, so a file
# that holds an `unsafe` declaration is rejected as `runs_code` before this rule is asked about it. The rule is off
# where the screen is off, so there is no text whose report could name one.
bad = screen(b"import Example.Statements\n\nunsafe def helper : Nat := 0\n\ntheorem Example.xor2_le_4 : Example.xor2_le_4.Statement := by decide\n", "Example.xor2_le_4")
say(bad is not None and bad[0] == "runs_code", "an `unsafe` declaration is refused by the screen, before any rule", bad)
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

# The export is this rule's one cost, and it is bounded. `findings()` is what the answer job calls: it reads the export
# only where a text holds something a rule names, only up to a ceiling, and nothing at all when the read fails — a
# rule that decides nothing must not cost an answer its finding. An export is read with `json.loads` line by line, so
# a line nested past the interpreter's recursion limit is one way a read fails.
CLOSURE = os.path.join(work, "closure.ndjson")
open(CLOSURE, "w", encoding="utf-8").write('{"meta":{"format":{"version":"3.1.0"}}}\n' + an_export(["Bounty.target", "Bounty.spare"]))
DEEP = os.path.join(work, "deep.ndjson")
open(DEEP, "w", encoding="utf-8").write('{"meta":{"format":{"version":"3.1.0"}}}\n' + '{"a":' * 100000 + "1" + "}" * 100000 + "\n")
one = [("the answer's file", "axiom spare : True\n")]
say([h["rule"] for h in findings(one, CLOSURE)] == ["unused_axiom_declaration"], "an export under the ceiling is read", findings(one, CLOSURE))
held = judge.MAX_HYGIENE_EXPORT            # the ceiling, put low for one call: a file of 128 MiB is not a test
judge.MAX_HYGIENE_EXPORT = 8
say(findings(one, CLOSURE) == [], "an export over the ceiling is not read, and nothing is claimed")
judge.MAX_HYGIENE_EXPORT = held
say(findings(one, DEEP) == [], "a read that fails claims nothing, and raises nothing")
say(findings(one, os.path.join(work, "no-such-export.ndjson")) == [], "an export that is not there claims nothing")
say(findings([("the answer's file", "theorem t : 2 + 2 = 4 := by decide\n")], DEEP) == [],
    "a text that names no rule does not open the export at all")
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
