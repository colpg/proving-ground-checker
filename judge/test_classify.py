"""Checks how the judge's output is read, on the judge's own wording.

Most readings are tested on real runs by the corpus. Some cannot be produced on demand: the judge's
checkers disagreeing about a proof, or a checker's message carrying a name that looks like one of
the judge's own lines. This file tests those readings, and their neighbours, on text put together
from lines the judge really prints. Run it with: python3 judge/test_classify.py"""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from judge import KERNELS, MAX_MESSAGE, OK_LINE, bounded, first_error, read_strict, whole_error  # noqa: E402

TH = "X.x"


def out(verbs, extra=(), closing=True):
    """The judge's standard output for six checkers, with `extra` lines put in after the third."""
    lines = []
    for i, (k, v) in enumerate(zip(KERNELS, verbs)):
        lines += ["Running %s kernel on solution" % k, "checked 572 declarations", "%s kernel %s the solution" % (k, v)]
        if i == 2: lines += list(extra)
    return "\n".join(lines + ([OK_LINE] if closing else [])) + "\n"


ALL, NONE = ["accepts"] * 6, ["rejected"] * 6
ONE_NO = ["accepts", "rejected", "accepts", "accepts", "accepts", "accepts"]
ONE_YES = ["rejected", "rejected", "accepts", "rejected", "rejected", "rejected"]
E = "error: Lean paranoid exited with 1\n"
# The error output of a real run, colpg/proving-ground-mod3 low_4_0 on 2026-11-30 (ledger entry 238): lean4lean ran
# out of its own steps on one declaration, the other five checkers accepted, and the verdict said `checkers_disagree`.
LIMIT = "uncaught exception: at _private.Proofs.low_4_0.0.FourCircuit.ck218: (kernel) deterministic timeout"
NOTE = "con-%s: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)"
EXIT = "error: lean4lean exited with 1"
REAL_238 = "\n".join([LIMIT, NOTE % "leche", NOTE % "ron", EXIT]) + "\n"
MISMATCH = "uncaught exception: at Proofs.x: (kernel) declaration type mismatch"
TWO_NO = ["accepts", "rejected", "rejected", "accepts", "accepts", "accepts"]
NANODA_NO = ["accepts", "accepts", "rejected", "accepts", "accepts", "accepts"]
err = lambda *lines: "\n".join(lines) + "\n"
# The error output of a second real run: Lean's judge with its six checkers on the maintainer's machine, 2026-11-30,
# on a theorem that evaluates a loop of 5,905 steps. Both Lean runs and nanoda accepted. lean4lean stopped as above,
# and con-leche and con-ron ran out of the fuel they give one declaration. The lines are as the judge printed them.
REAL_THREE = ('WARNING: Sandbox disabled, this run is not trustworthy.\n'
              'uncaught exception: at Super.trial7._proof_1_1: (kernel) deterministic timeout\n'
              'con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)\n'
              'con-leche: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul\n'
              'con-leche: internal error: fuel exhausted: defeq loop [at theorem Super.trial7._proof_1_1, fold position 368] (--verified) t=27.6s\n'
              'con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)\n'
              'con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul\n'
              'con-ron: error: fuel exhausted: defeq loop [at thm Super.trial7._proof_1_1, fold position 368] (--verified) t=13.753s\n'
              'error: lean4lean exited with 1\n')
L4L, HOIST = REAL_THREE.split("\n")[1], "con-%s: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul"
FUEL_L, FUEL_R = REAL_THREE.split("\n")[4], REAL_THREE.split("\n")[7]
assert FUEL_L.startswith("con-leche: internal error: fuel exhausted") and FUEL_R.startswith("con-ron: error: fuel exhausted") and L4L.endswith("deterministic timeout")
THREE_NO = ["accepts", "rejected", "accepts", "rejected", "rejected", "accepts"]
LECHE_NO = ["accepts", "accepts", "accepts", "rejected", "accepts", "accepts"]
RON_NO = ["accepts", "accepts", "accepts", "accepts", "rejected", "accepts"]
L4L_LECHE_NO = ["accepts", "rejected", "accepts", "rejected", "accepts", "accepts"]
NOTES_L, NOTES_R = (NOTE % "leche", HOIST % "leche"), (NOTE % "ron", HOIST % "ron")
CASES = [
    ("every checker accepts", 0, out(ALL), "", ("accepted", "accepted")),
    ("every checker rejects", 1, out(NONE, closing=False), E, ("rejected", "checker_rejected")),
    ("one checker rejects, five accept", 1, out(ONE_NO, closing=False), E, ("rejected", "checkers_disagree")),
    ("one checker accepts, five reject", 1, out(ONE_YES, closing=False), E, ("rejected", "checkers_disagree")),
    # A checker that stopped at a limit of its own, while others accepted, found no error: `checker_limit`.
    ("the real error output of ledger entry 238", 1, out(ONE_NO, closing=False), REAL_238, ("rejected", "checker_limit")),
    ("the limit line and the judge's exit line alone", 1, out(ONE_NO, closing=False), err(LIMIT, EXIT), ("rejected", "checker_limit")),
    # It is that reading only when the whole error output is accounted for. Whatever is judged can add lines to it.
    ("the limit line, and one line nobody knows", 1, out(ONE_NO, closing=False), err(LIMIT, "something else", EXIT), ("rejected", "checkers_disagree")),
    ("the limit line, and a second exception naming an error", 1, out(ONE_NO, closing=False), err(LIMIT, MISMATCH, EXIT), ("rejected", "checkers_disagree")),
    ("an error first, then a limit line", 1, out(ONE_NO, closing=False), err(MISMATCH, LIMIT, EXIT), ("rejected", "checkers_disagree")),
    ("a name with a line break turns an error into a limit line and a rest", 1, out(ONE_NO, closing=False),
     err("uncaught exception: at a: (kernel) deterministic timeout", "b: (kernel) declaration type mismatch", EXIT), ("rejected", "checkers_disagree")),
    ("the limit line after a note, where a later checker could have printed it", 1, out(ONE_NO, closing=False), err(NOTE % "leche", LIMIT, EXIT), ("rejected", "checkers_disagree")),
    ("two limit lines", 1, out(ONE_NO, closing=False), err(LIMIT, LIMIT, EXIT), ("rejected", "checkers_disagree")),
    ("the exit line names a checker that did not refuse", 1, out(ONE_NO, closing=False), err(LIMIT, "error: nanoda exited with 1"), ("rejected", "checkers_disagree")),
    ("lean4lean's limit line, but the checker that refused is another", 1, out(NANODA_NO, closing=False), err(LIMIT, "error: nanoda exited with 1"), ("rejected", "checkers_disagree")),
    ("lean4lean at its limit and a second checker refusing", 1, out(TWO_NO, closing=False), err(LIMIT, EXIT, "error: nanoda exited with 1"), ("rejected", "checkers_disagree")),
    ("every checker refuses, one of them at its limit", 1, out(NONE, closing=False), err(LIMIT, EXIT), ("rejected", "checker_rejected")),
    ("the limit line, yet every checker accepts", 0, out(ALL), err(LIMIT), ("accepted", "accepted")),
    # Two more checkers have a limit of their own, and say so in one line after their notes.
    ("the real error output of three checkers at their limits", 1, out(THREE_NO, closing=False), REAL_THREE, ("rejected", "checker_limit")),
    ("con-leche alone out of fuel, put together from the real lines", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_L, *NOTES_R), ("rejected", "checker_limit")),
    ("con-ron alone out of fuel, put together from the real lines", 1, out(RON_NO, closing=False), err(*NOTES_L, *NOTES_R, FUEL_R), ("rejected", "checker_limit")),
    ("con-leche out of fuel, with the judge's line that it exited", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_L, *NOTES_R, "error: con-leche exited with 1"), ("rejected", "checker_limit")),
    # The same narrowness as before: every line accounted for, each in its checker's place.
    ("con-leche refuses, and says nothing but its notes", 1, out(LECHE_NO, closing=False), err(*NOTES_L, *NOTES_R), ("rejected", "checkers_disagree")),
    ("con-leche refuses, and the fuel line is con-ron's", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_R), ("rejected", "checkers_disagree")),
    ("con-leche's fuel line, but con-leche accepted and lean4lean refused", 1, out(ONE_NO, closing=False), err(L4L, *NOTES_L, FUEL_L, *NOTES_R, EXIT), ("rejected", "checkers_disagree")),
    ("two fuel lines from con-leche", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_L, FUEL_L, *NOTES_R), ("rejected", "checkers_disagree")),
    ("con-leche's fuel line, then an error of con-leche's", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_L, "con-leche: error: declaration type mismatch [at theorem X.x]"), ("rejected", "checkers_disagree")),
    ("an error of con-leche's, then its fuel line", 1, out(LECHE_NO, closing=False), err(*NOTES_L, "con-leche: error: declaration type mismatch [at theorem X.x]", FUEL_L), ("rejected", "checkers_disagree")),
    ("a name with a line break turns con-leche's error into a fuel line and a rest", 1, out(LECHE_NO, closing=False),
     err(*NOTES_L, "con-leche: internal error: fuel exhausted: defeq loop [at theorem a, fold position 1] (--verified) t=1s", "b: declaration type mismatch]"), ("rejected", "checkers_disagree")),
    ("con-leche's fuel line with more on the same line", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_L + " and a type mismatch"), ("rejected", "checkers_disagree")),
    ("con-leche's notes after its fuel line", 1, out(LECHE_NO, closing=False), err(FUEL_L, *NOTES_L), ("rejected", "checkers_disagree")),
    ("lean4lean's limit line after con-leche's lines, out of its place", 1, out(L4L_LECHE_NO, closing=False), err(*NOTES_L, FUEL_L, L4L, EXIT), ("rejected", "checkers_disagree")),
    ("con-ron's notes before con-leche's", 1, out(LECHE_NO, closing=False), err(*NOTES_R, *NOTES_L, FUEL_L), ("rejected", "checkers_disagree")),
    ("a note in con-leche's words under another checker's name", 1, out(LECHE_NO, closing=False), err(*NOTES_L, FUEL_L, "nanoda: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul"), ("rejected", "checkers_disagree")),
    ("a note after the judge's exit line", 1, out(ONE_NO, closing=False), err(LIMIT, EXIT, NOTE % "leche"), ("rejected", "checkers_disagree")),
    ("every checker refuses, three of them at their limits", 1, out(NONE, closing=False), REAL_THREE, ("rejected", "checker_rejected")),
    ("three checkers at their limits, yet every checker accepts", 0, out(ALL), REAL_THREE, ("accepted", "accepted")),
    # The comparison's refusals: the first line of the error output, in the judge's fixed words.
    ("a different statement", 1, "", "error: Challenge and solution theorem statement do not match: 'X.x'\n", ("rejected", "statement_mismatch")),
    ("a changed definition", 1, "", "error: Const does not match between challenge and target 'X.x.Statement'\n", ("rejected", "definition_mismatch")),
    ("an axiom that is not permitted", 1, "", "error: Illegal axiom detected: 'sorryAx'\n", ("rejected", "illegal_axiom")),
    ("the theorem is not in the export", 1, "", "error: Const not found in solution: 'X.x'\n", ("rejected", "theorem_missing")),
    ("some other constant is not in the export", 1, "", "error: Const not found in solution: 'Y.y'\n", ("rejected", "unrecognised")),
    # What is judged can add text, and can take none away. Added lines must never change the reading.
    ("all reject, and a name prints an accepting line", 1, out(NONE, ["nanoda kernel accepts the solution"], closing=False), E, ("rejected", "unrecognised")),
    ("all reject, and a name prints the closing line", 1, out(NONE, [OK_LINE], closing=False), E, ("rejected", "unrecognised")),
    ("all reject, and a name prints a whole accepting run", 1, out(NONE, out(ALL).split("\n"), closing=False), E, ("rejected", "unrecognised")),
    ("all accept, and a name prints a rejecting line", 0, out(ALL, ["con-ron kernel rejected the solution"]), "", ("rejected", "unrecognised")),
    ("a refusal's words, but not on the first line", 1, "", "something else\nerror: Illegal axiom detected: 'sorryAx'\n", ("rejected", "unrecognised")),
    ("a refusal's words inside a longer first line", 1, "", "note: error: Illegal axiom detected: 'sorryAx'\n", ("rejected", "unrecognised")),
    # The exit code alone is never believed, in either direction.
    ("exit 0 without the closing line", 0, out(ALL, closing=False), "", ("rejected", "unrecognised")),
    ("every checker accepts, yet exit 1", 1, out(ALL), "", ("rejected", "unrecognised")),
    ("every checker rejects, yet exit 0", 0, out(NONE, closing=False), "", ("rejected", "unrecognised")),
    ("exit 1 and nothing the judge is known to say", 1, "", "bwrap: setting up uid map: Permission denied\n", ("rejected", "unrecognised")),
    ("a checker is missing from the run", 1, "\n".join(out(NONE, closing=False).split("\n")[3:]), E, ("rejected", "unrecognised")),
    ("the checkers in another order", 1, "\n".join(out(NONE, closing=False).split("\n")[3:6] + out(NONE, closing=False).split("\n")[0:3] + out(NONE, closing=False).split("\n")[6:]), E, ("rejected", "unrecognised")),
    ("the time budget ran out", None, "", "", ("rejected", "timeout")),
]

wrong = 0
for label, rc, o, e, want in CASES:
    got = read_strict(rc, o, e, TH)[:2]
    good = got == want; wrong += not good
    print("%-5s %-54s %s" % ("ok" if good else "WRONG", label, "/".join(got)))

# What the new reading says: the checker and its limit, then the checkers that accepted, and nothing from the answer.
said = read_strict(1, out(ONE_NO, closing=False), REAL_238, TH)[2]
for label, good in (("the limit's message names the checker and the limit", said.startswith("lean4lean (deterministic timeout) stopped at a limit of its own")),
                    ("  and the five that accepted", said.endswith("accepted by Lean paranoid, nanoda, con-leche, con-ron, Lean default")),
                    ("  and no name from the answer", "FourCircuit" not in said and "ck218" not in said)):
    wrong += not good
    print("%-5s message: %s" % ("ok" if good else "WRONG", label))

said3 = read_strict(1, out(THREE_NO, closing=False), REAL_THREE, TH)[2]
for label, good in (("three limits: each checker with its limit", said3.startswith("lean4lean (deterministic timeout), con-leche (fuel exhausted), con-ron (fuel exhausted) each stopped at a limit of its own")),
                    ("  and the three that accepted", said3.endswith("accepted by Lean paranoid, nanoda, Lean default")),
                    ("  and no name from the answer", "trial7" not in said3 and "Super" not in said3 and "fold position" not in said3)):
    wrong += not good
    print("%-5s message: %s" % ("ok" if good else "WRONG", label))

# What each checker took: read from the judge's output while it grows. The clock is given here, so nothing waits.
import tempfile                                                                      # noqa: E402
import judge as J                                                                    # noqa: E402
clock = [0.0]
with tempfile.NamedTemporaryFile("wb", delete=False) as f: path = f.name
first, look = J.kernel_clock(path, now=lambda: clock[0])
def add(text, t):
    with open(path, "ab") as g: g.write(text.encode("utf-8"))
    clock[0] = t; look()
add("Running Lean paranoid kernel on solution\n", 1.0)
add("Lean paranoid kernel accepts the solution\nRunning lean4lean kernel on solution\nlean4lean took 1180\n", 6.0)
add("lean4lean kernel rejected the solution\nRunning nanoda kernel on solu", 13.0)   # the last line is not whole yet
add("tion\n", 14.0)
add("Lean paranoid kernel accepts the solution\n", 17.0)                            # a name prints a line of the judge's again
add("nanoda kernel accepts the solution", 20.0); look(True)                          # the last line has no line break
rows = J.kernel_times(first, 20.0)
with tempfile.NamedTemporaryFile("wb", delete=False) as f: f.write(out(ALL).encode("utf-8")); whole = f.name
first2, look2 = J.kernel_clock(whole, now=lambda: clock[0]); clock[0] = 50.0; look2(True)
group = tempfile.mkdtemp(); kept = J.CGROUP
def peak(text):
    with open(os.path.join(group, "memory.peak"), "w") as g: g.write(text)
    J.CGROUP = group
    try: return J.memory_peak()
    finally: J.CGROUP = kept
J.CGROUP = ""; no_group = J.memory_peak(); J.CGROUP = kept
TIMES = [
    ("a checker's time runs from its starting line to its finding", rows[0] == {"name": "Lean paranoid", "outcome": "accepted", "seconds": 5.0}),
    ("a checker that refused is timed the same way", rows[1] == {"name": "lean4lean", "outcome": "rejected", "seconds": 7.0}),
    ("a line counts from when it is whole, and a last line without a break is read", rows[2] == {"name": "nanoda", "outcome": "accepted", "seconds": 6.0}),
    ("a line printed a second time does not move the first", first[("accepts", "Lean paranoid")] == 6.0),
    ("a checker that never started has no outcome and no time", rows[3:] == [{"name": k, "outcome": None, "seconds": None} for k in KERNELS[3:]]),
    ("every checker is listed, in the judge's order", [r["name"] for r in rows] == list(KERNELS)),
    ("output that arrived in one piece after a long run times nothing", all(r["seconds"] is None and r["outcome"] == "accepted" for r in J.kernel_times(first2, 50.0))),
    ("  but a run of two seconds may have been that quick", all(r["seconds"] == 0.0 for r in J.kernel_times(first2, 2.0))),
    ("the peak of memory is read from the control group", peak("123456789\n") == 123456789),
    ("  and is nothing when the file holds no number", peak("max\n") is None),
    ("  and nothing without a control group", no_group is None),
]
for label, good in TIMES:
    wrong += not good
    print("%-5s measure: %s" % ("ok" if good else "WRONG", label))
os.unlink(path); os.unlink(whole)

# The message of an answer that does not build. This is the build's output from a real check of
# 2026-11-29, the first answer the live system refused: `rfl` where a rewrite was needed. Until
# then the message was the error's first line, which ends in the middle of Lean's sentence.
ERROR = """error: Proofs/adj_symm.lean:10:4: Tactic `rfl` failed: The left-hand side
  x
is not definitionally equal to the right-hand side
  flip i y

case refine_2
x y : List Bool
i : Nat
hi : i < x.length
hy : y = flip i x
⊢ x = flip i y"""
BUILD = """✔ [8/11] Built Proofs.length_flip (178ms)
✖ [10/11] Building Proofs.adj_symm (140ms)
trace: .> LEAN_PATH=/home/runner/work/goal/.lake/build/lib/lean /opt/lean-4.36.0/bin/lean /home/runner/work/goal/Proofs/adj_symm.lean --json
%s
Some required targets logged failures:
- Proofs.adj_symm
error: build failed
"""
SECOND = "error: Proofs/adj_symm.lean:12:2: unsolved goals\n⊢ False"
LONG = "error: Proofs/a.lean:1:0: unsolved goals\n" + "\n".join("h%d : x%d = y%d" % (i, i, i) for i in range(400)) + "\n⊢ False"
whole = lambda s, *also: [l for l in s.split("\n")[:-1] if l not in ERROR.split("\n") + LONG.split("\n") + list(also)]
MESSAGES = [
    ("the whole first error, and nothing of Lake's", whole_error(BUILD % ERROR, "d") == ERROR),
    ("the first error only, when a second follows", whole_error(BUILD % (ERROR + "\n" + SECOND), "d") == ERROR),
    ("it ends at a warning", whole_error(BUILD % (ERROR + "\nwarning: Proofs/adj_symm.lean:3:0: unused variable"), "d") == ERROR),
    ("it ends at the next file's line of the build", whole_error(BUILD % (ERROR + "\n✖ [11/11] Building Proofs.other (9ms)"), "d") == ERROR),
    ("with no error line, the default", whole_error("✔ [2/11] Built Khrapchenko.Defs (215ms)\nerror: build failed\n", "the answer does not build") == "the answer does not build"),
    ("a long error is held to the bound", len(whole_error(BUILD % LONG, "d")) <= MAX_MESSAGE),
    ("  and says how long it was", whole_error(BUILD % LONG, "d").endswith("\n[cut: this message is %d characters long]" % len(LONG))),
    ("  and is cut at the end of a line", whole(whole_error(BUILD % LONG, "d")) == []),
    ("  and keeps more than the old 300 characters", len(whole_error(BUILD % LONG, "d")) > 1500),
    ("one line longer than the bound is held to it too", len(bounded("x" * 5000)) <= MAX_MESSAGE and bounded("x" * 5000).endswith("[cut: this message is 5000 characters long]")),
    ("a message inside the bound is left as it is", bounded(ERROR) == ERROR and bounded("") == ""),
    ("first_error still gives one line, for a challenge that does not build", first_error(BUILD % ERROR, "d") == ERROR.split("\n")[0]),
]
for label, good in MESSAGES:
    wrong += not good
    print("%-5s message: %s" % ("ok" if good else "WRONG", label))
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
