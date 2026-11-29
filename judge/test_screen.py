"""Checks the form screen: the part that refuses a file which would run code while it builds, and
the test for whether a file declares its theorem.

The corpus shows that each refused construct really runs code. This file tests the rule itself, on
small pieces of text: what it must refuse, the ways of writing a refused thing that must not slip
past, and the honest text it must leave alone.

The declaration test is held to two things. It must find exactly what the pattern it replaced
found, on a table of cases and on every short text over a small alphabet. And it must take time
linear in the file: the old pattern took minutes on a file of blank lines that every other part of
the screen lets through. Run it with: python3 judge/test_screen.py"""
import itertools, os, re, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from judge import MAX_ANSWER, declares, runs_code, screen  # noqa: E402

REFUSED = [
    '#eval 1 + 1', '#eval! foo', 'run_cmd pure ()', 'run_elab pure ()', 'run_meta pure ()',
    'initialize x : Nat ← pure 1', 'builtin_initialize pure ()',
    'elab "x" : command => pure ()', 'elab_rules : command | `(x) => pure ()',
    'macro "x" : term => `(1)', 'macro_rules | `(x) => `(1)', 'syntax "x" : term', 'declare_syntax_cat c',
    'simproc s (_ + _) := fun _ => return .continue', 'dsimproc s (_ + _) := fun _ => return .continue',
    'simproc_decl s (_ + _) := fun _ => return .continue', 'builtin_simproc s (_) := x',
    'example : True := by run_tac pure ()', 'example : True := by_elab pure ()',
    '@[term_elab x] def f := 1', '@[command_elab x] def f := 1', '@[tactic x] def f := 1',
    '@[implemented_by g] def f := 1', '@[extern "c_f"] def f : Nat := 1', '@[init] def f := 1',
    '@[builtin_term_elab x] def f := 1', '@[macro x] def f := 1', '@[app_delab x] def f := 1', '@[export c_f] def f := 1',
    'def f : IO Unit := pure ()', 'def f : EIO Nat Unit := pure ()', 'def f : BaseIO Unit := pure ()',
    'def f := unsafeIO x', 'def f := unsafeBaseIO x', 'unsafe def f := 1',
    'def f : MetaM Unit := pure ()', 'def f : TacticM Unit := pure ()', 'def f : CommandElabM Unit := pure ()',
    # ways of writing a refused thing that must not slip past
    'def f := _root_.IO.println "x"', 'def f := Lean.IO.x', 'local macro "x" : term => `(1)', 'scoped syntax "x" : term',
    '@[simp, tactic x] def f := 1', '@[simp,\n  implemented_by g] def f := 1', '@[ extern "c" ] def f := 1',
    'attribute [local command_elab x] f', 'attribute\n  [init] f', 'open Lean in\nmacro "x" : term => `(1)',
    'theorem t : True := by\n  first | run_tac pure () | trivial', '-- a comment that says #eval', '/- IO -/',
    # an attribute list must be readable to its end as plain words, and hold only attributes an answer may use
    '@[/- ] -/ command_elab Lean.Parser.Command.check] def f := 1', '@[deprecated "]" (since := "2026-01-01"), command_elab x] def f := 1',
    'attribute [/- ] -/ extern "c_f"] f', '@[aesop safe (rule_sets := [A]), command_elab x] def f := 1', '@[simp -- ]\n, init] def f := 1',
    '@[positivity _] def f := 1', '@[norm_num _ + _] def f := 1', '@[aesop norm tactic] def f := 1', '@[some_new_attribute] def f := 1',
    '@[simp, some_new_attribute] theorem t : True := trivial', '@[] def f := 1', 'attribute [-simp] foo',
    # names found in review that reach the elaborator or the system without the older words
    'def f : Lean.Elab.Command.CommandElab := fun _ => pure ()', 'def f : Lean.Elab.Term.TermElab := x', 'import Lake', 'def f := Lake.testProc x',
    'def f := Lean.Elab.runFrontend x', 'def f := Lean.loadDynlib x',
]
ALLOWED = [
    'theorem t : True := trivial', 'theorem t : 2 + 2 = 4 := by decide', 'lemma t (a b : Nat) : a + b = b + a := by omega',
    'open Real Nat in\ntheorem t : True := trivial', 'set_option maxRecDepth 2000 in\ntheorem t : True := trivial',
    'private def helper (n : Nat) : Nat := n + 1', 'instance : Inhabited Nat := ⟨0⟩', 'local notation "‖" x "‖" => norm x',
    '@[simp] theorem t : True := trivial', '@[local simp] lemma t : True := trivial', 'attribute [local instance] foo',
    'noncomputable def f : Nat := Classical.choice ⟨0⟩', 'theorem t : x ∈ Set.Ioo 0 1 := sorry',
    # longer words that hold a refused one
    'def macros_done := 1', 'def elaborate := 1', 'def syntaxTree := 1', 'def IOO := 1', 'def myIO := 1', 'def unsafely := 1',
    'theorem t : True := by simp only [foo, -simprocs]', 'def initialized := 1', 'def f := x.run_cmds', 'def tactic := 1',
    'def init := 1', 'def extern := 1', 'theorem export_ok : True := trivial',
    '@[simp, norm_cast] theorem t : True := trivial', '@[ext] theorem t : True := trivial', '@[reducible] def f := 1',
    '@[to_additive] theorem t : True := trivial', '@[local simp, scoped instance] def f := 1', '@[simp ←] theorem t : True := trivial',
    'attribute [local simp] foo bar', '@[simp]\ntheorem t : True := trivial', 'import Mathlib.Tactic.Linarith', 'open Lean.Elab.Tactic in\ntheorem t : True := trivial',
]

wrong = 0
for text in REFUSED:
    got = runs_code(text); good = got is not None; wrong += not good
    print("%-5s refused  %-58s %s" % ("ok" if good else "WRONG", text.replace("\n", " / ")[:58], "`%s`, %s" % (got[1], got[0]) if got else "it was let through"))
for text in ALLOWED:
    got = runs_code(text); good = got is None; wrong += not good
    print("%-5s allowed  %-58s %s" % ("ok" if good else "WRONG", text.replace("\n", " / ")[:58], "" if good else "refused for `%s`" % got[1]))

# ---- the declaration test ----
T = "Goal.thm"; D = "theorem " + T
OLD = re.compile(r"^\s*(?:theorem|lemma)\s+%s(?![A-Za-z0-9_'.])" % re.escape(T), re.M)  # the pattern before, kept here to compare with
DECLARES = [
    (D + " : True := trivial", True), ("lemma " + T + " : True := trivial", True), ("  " + D, True), ("\t" + D, True), ("\n\n\n" + D, True),
    ("import X\n\n" + D + " :\n  True := trivial", True), ("\r\n" + D, True), ("\v" + D, True), ("\f" + D, True), ("\u00a0" + D, True), ("\u2003" + D, True),
    ("theorem\n  " + T + " : True", True), ("lemma\t\n\r " + T, True), ("   \n \t \n   " + D, True), (D + "\n" + D, True),
    ("x " + D, False), ("-- " + D, False), ("private " + D, False), (D + "y : True", False), (D + "' : True", False), (D + ".more : True", False), (D + "_2 : True", False),
    ("theorem" + T, False), ("theorems " + T, False), ("def " + T + " := 1", False), ("", False), ("\n" * 50, False), ("theorem Other.thm : True", False),
]
for text, want in DECLARES:
    got = declares(text, T); was = OLD.search(text) is not None; good = got == want == was; wrong += not good
    print("%-5s declares %-58s %s" % ("ok" if good else "WRONG", repr(text)[:58], "yes" if got else "no") + ("" if got == was else "  (the pattern before said otherwise)"))
# Every text of up to six pieces over a small alphabet: the two must agree on all of them.
PIECES = ["\n", " ", "\t", "\r", D, "theorem", T, "x", "lemma"]; differ = 0; n = 0
for k in range(7):
    for combo in itertools.product(PIECES, repeat=k):
        text = "".join(combo); n += 1; differ += declares(text, T) != (OLD.search(text) is not None)
wrong += bool(differ)
print("%-5s declares the same as the pattern before on all %d short texts %s" % ("WRONG" if differ else "ok", n, "" if not differ else "(%d differ)" % differ))
# Time. 30,000 blank lines took the pattern before several seconds; then the largest file the screen lets through.
t0 = time.time(); declares("\n" * 30000, T); quick = time.time() - t0; good = quick < 0.5; wrong += not good
print("%-5s declares 30,000 blank lines read in %.3f s (under 0.5 s is linear)" % ("ok" if good else "WRONG", quick))
if good:
    raw = b"\n" * MAX_ANSWER; t0 = time.time(); got = screen(raw, T); whole = time.time() - t0; good = whole < 2 and got is not None and got[0] == "theorem_missing"; wrong += not good
    print("%-5s screen   the largest file of blank lines it lets through, refused as %s in %.3f s" % ("ok" if good else "WRONG", got[0] if got else None, whole))
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
