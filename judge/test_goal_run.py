"""test_goal_run.py --goal DIR [--in-place]

Runs a goal check's steps for real, on one machine, on copies of a goal whose answers all build
(the goal template is one). It checks that:

  - the fingerprints step gives a hash for every problem, every settle problem's negation and
    every cut, and each is the hash the challenge job of a check gives for the same challenge,
    made here in another copy of the goal;
  - the plain build builds every answer, and lists none;
  - an answer that has been replaced by one that does not build is the one file listed;
  - a statement that no longer exists fails the goal, and no fingerprint is given;
  - a goal that still holds its answers is not touched by the fingerprints step;
  - the report made from each of these says so.

With --in-place it works in the goal directory itself and makes no copy. That is for a goal with
dependencies, where each copy would need them again: it moves the answers aside for the
fingerprints step and puts them back, and checks the first three points only.

Runs `lake` and `bwrap`, and writes copies of the goal into a temporary directory that it removes.
It is meant for a machine that is thrown away afterwards; PG_JUDGE_NO_SANDBOX=1 runs it without a
sandbox, on a goal one wrote oneself.
Run it with: python3 judge/test_goal_run.py --goal <a checkout of the goal template>"""
import argparse, json, os, shutil, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import goal_check as G, judge  # noqa: E402

ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False); ap.add_argument("--goal", required=True); ap.add_argument("--in-place", action="store_true")
A = ap.parse_args(); SOURCE = os.path.abspath(A.goal); tmp = tempfile.mkdtemp(prefix="pg-goal-run-"); wrong = 0; n = 0
ENV = {"CHECK": "selftest", "CHECK_KIND": "sync", "PG_GOAL_REPOSITORY": "colpg/proving-ground-goal-template", "PG_GOAL_COMMIT": "0" * 40}
outputs = lambda F: dict(ENV, STATE=F["state"], REASON=F["reason_code"], MESSAGE=json.dumps(F["message"]), LEAN=json.dumps(F["lean"]), FAILED=json.dumps(F["failed_challenges"]),
                         FINGERPRINTS=json.dumps(F["fingerprints"]), NEGATIONS=json.dumps(F["negation_fingerprints"]), CUTS=json.dumps(F["cut_fingerprints"]))
BOTH = {"fingerprints": "success", "build": "success"}


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-72s %s" % ("ok" if good else "WRONG", label, note), flush=True)


def copy(bare=False):
    """A copy of the goal with nothing built in it; `bare` takes every answer out, as the workflow does."""
    global n
    n += 1; d = os.path.join(tmp, "g%d" % n)
    shutil.copytree(SOURCE, d, symlinks=True, ignore=shutil.ignore_patterns(".lake", ".git"))
    if bare:
        for sub in ("Proofs", "Cuts"): shutil.rmtree(os.path.join(d, sub), ignore_errors=True)
    return d


refused, found = G.precheck(SOURCE)
said(refused is None and found["problems"], "the precheck lets the goal through", "%d problems, %d to settle, %d cuts" % tuple(len(found[k]) for k in ("problems", "settle", "cuts")))
if refused: sys.exit("this test needs a goal the precheck lets through: %s" % (refused,))
answers = G.answers_in(SOURCE)
if A.in_place:
    if not answers: sys.exit("this test needs a goal with at least one answer")
    kept = os.path.join(tmp, "kept"); os.makedirs(kept)
    for sub_ in ("Proofs", "Cuts"):
        if os.path.isdir(os.path.join(SOURCE, sub_)): shutil.move(os.path.join(SOURCE, sub_), os.path.join(kept, sub_))
    try: F = G.fingerprints(SOURCE, 3000)
    finally:
        for sub_ in os.listdir(kept): shutil.move(os.path.join(kept, sub_), os.path.join(SOURCE, sub_))
    said(F["state"] == "passed" and sorted(F["fingerprints"]) == found["problems"] and sorted(F["negation_fingerprints"]) == found["settle"] and sorted(F["cut_fingerprints"]) == found["cuts"],
         "fingerprints: one for every problem, every negation and every cut", "%s %s | %s" % (F["state"], F["reason_code"], F["message"]))
    first = found["problems"][0]; theirs = judge.make_challenge(SOURCE, first, "proof", os.path.join(tmp, "c"))["fingerprint"]
    said(F["fingerprints"].get(first) == theirs, "fingerprints: the proof of %s has the hash a check's challenge job gives" % first, theirs[:16])
    B = G.plain_build(SOURCE, 900, 3000)
    said(B["state"] == "done" and B["files"] == len(answers) and not B["not_building"] and not B["not_reached"], "build: every answer of the goal builds, and none is listed", "%d files in %s s" % (B["files"], B.get("seconds")))
    R = G.report(outputs(F), BOTH, B)
    said(R["outcome"] == "passed" and R["fingerprints"] == F["fingerprints"] and R["not_building"] == [] and "fault_kind" not in R, "report: passed, with the fingerprints and no file listed", "")
    shutil.rmtree(tmp, ignore_errors=True); print("%d wrong" % wrong); sys.exit(1 if wrong else 0)
if not answers or not found["settle"] or not found["cuts"]: sys.exit("this test needs a goal with answers, a settle problem and a cut")

F = G.fingerprints(copy(bare=True), 3000)
said(F["state"] == "passed" and sorted(F["fingerprints"]) == found["problems"] and sorted(F["negation_fingerprints"]) == found["settle"] and sorted(F["cut_fingerprints"]) == found["cuts"],
     "fingerprints: one for every problem, every negation and every cut", "%s %s | %s" % (F["state"], F["reason_code"], F["message"]))
for ident, kind, where in ((found["problems"][0], "proof", "fingerprints"), (found["settle"][0], "refutation", "negation_fingerprints"), (found["cuts"][0], "cut", "cut_fingerprints")):
    # What the challenge job of a check does, in a copy of the goal as that job is given it: answers and all.
    theirs = judge.make_challenge(copy(), ident, kind, os.path.join(tmp, "c%d" % n))["fingerprint"]
    said(F[where].get(ident) == theirs, "fingerprints: the %s of %s has the hash a check's challenge job gives" % (kind, ident), theirs[:16])

B = G.plain_build(copy(), 600, 3000)
said(B["state"] == "done" and B["files"] == len(answers) and not B["not_building"] and not B["not_reached"], "build: every answer of the goal builds, and none is listed", "%d files" % B["files"])

broken = copy(); victim = answers[0]
open(os.path.join(broken, victim), "w", encoding="utf-8").write("theorem this_is_no_answer : (0 : Nat) = 1 := rfl\n")
B2 = G.plain_build(broken, 600, 3000)
said(B2["state"] == "done" and B2["not_building"] == [victim], "build: an answer replaced by one that does not build is the one file listed", str(B2["not_building"]))

gone = copy(bare=True); first = found["problems"][0]; path = os.path.join(gone, "proving-ground", "problems", first + ".toml")
text = open(path, encoding="utf-8").read(); name = judge.manifest(gone, "problems", first)["statement"]
open(path, "w", encoding="utf-8").write(text.replace('"%s"' % name, '"%s.NoSuchStatement"' % name))
F2 = G.fingerprints(gone, 3000)
said((F2["state"], F2["reason_code"]) == ("failed", "challenge_does_not_build") and not any(F2[m] for m in G.MAPS) and F2["failed_challenges"] and F2["failed_challenges"][0]["id"] == first,
     "fingerprints: a statement that no longer exists fails the goal, with no fingerprint", "%s %s | %s" % (F2["state"], F2["reason_code"], F2["message"][:90]))

F3 = G.fingerprints(copy(), 3000)
said((F3["state"], F3["reason_code"]) == ("fault", "answers_present"), "fingerprints: a goal that still holds its answers is not touched", "%s %s" % (F3["state"], F3["reason_code"]))

R = G.report(outputs(F), BOTH, B)
said(R["outcome"] == "passed" and R["fingerprints"] == F["fingerprints"] and R["not_building"] == [] and "fault_kind" not in R and R["judge"]["lean"], "report: passed, with the fingerprints and no file listed", R["judge"]["lean"])
R = G.report(outputs(F), BOTH, B2)
said(R["outcome"] == "passed" and R["not_building"] == [victim], "report: passed, with the answer that does not build listed", str(R["not_building"]))
R = G.report(outputs(F2), BOTH, B)
said(R["outcome"] == "failed" and R["reason_code"] == "challenge_does_not_build" and not R["fingerprints"] and not R["not_building"], "report: failed, with no fingerprint, when a statement no longer exists", R["message"][:70])

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
