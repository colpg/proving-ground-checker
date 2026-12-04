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
  - a cut that is given beside the goal's own gets the fingerprint it would have as a cut of the
    goal's own under the same id, which is what lets a goal take such a cut into its repository
    without making its answer stale; under another id, with its children in another order or
    under another theorem's name it gets a different one; one that names a problem the goal does
    not have, or stands under the id of a cut of the goal's own, is refused by name; and the goal
    passes with the same fingerprints of its own throughout;
  - a check that is asked to keep to some problems makes the challenges of those problems, of
    their negations and of the cuts that name one of them, each with the fingerprint it has in a
    check of the whole goal, and no other: a statement that no longer exists does not fail it
    unless its problem was named; and a name that is no problem of the goal fails it before
    anything is built;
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
outputs = lambda F, given=(): dict(ENV, STATE=F["state"], REASON=F["reason_code"], MESSAGE=json.dumps(F["message"]), LEAN=json.dumps(F["lean"]), FAILED=json.dumps(F["failed_challenges"]),
                                   FINGERPRINTS=json.dumps(F["fingerprints"]), NEGATIONS=json.dumps(F["negation_fingerprints"]), CUTS=json.dumps(F["cut_fingerprints"]),
                                   EXTRA_CUTS=json.dumps(list(given)) if given else "", EXTRA=json.dumps(F["extra_cut_fingerprints"]), EXTRA_REFUSED=json.dumps(F["extra_cuts_refused"]))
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

# Cuts that are given beside the goal's own. The first says what the goal's first cut says, under another id.
theirs = judge.manifest(SOURCE, "cuts", found["cuts"][0]); T = {k: theirs[k] for k in ("parent", "children", "theorem")}
GIVEN = [dict(T, id="given_same"), dict(T, id="given_turned", children=T["children"][::-1]), dict(T, id="given_unknown", children=T["children"] + ["no_such_problem"]),
         dict(T, id=found["cuts"][0]), dict(T, id="given_other_name", theorem=T["theorem"] + "_again")]
if len(T["children"]) < 2 or T["children"] == T["children"][::-1]: sys.exit("this test needs a cut with two or more children")
GIVEN = G.read_extra_cuts(json.dumps(GIVEN))
F4 = G.fingerprints(copy(bare=True), 3000, GIVEN); X4 = F4["extra_cut_fingerprints"]; no4 = {r["id"]: r["reason_code"] for r in F4["extra_cuts_refused"]}
said(F4["state"] == "passed" and all(F4[m] == F[m] for m in G.MAPS), "given cuts: the goal passes, with the fingerprints of its own that it has without them", "%s | %s" % (F4["state"], F4["message"]))
# The same cut written into a copy of the goal as a cut of its own, under the given cut's id: one challenge, one fingerprint.
taken = copy(bare=True)
open(os.path.join(taken, "proving-ground", "cuts", "given_same.toml"), "w", encoding="utf-8").write('id = "given_same"\nparent = %s\nchildren = %s\ntheorem = %s\n' % tuple(json.dumps(T[k]) for k in ("parent", "children", "theorem")))
as_own = judge.make_challenge(taken, "given_same", "cut", os.path.join(tmp, "c%d" % n))["fingerprint"]
said(X4.get("given_same") == as_own, "given cuts: one has the fingerprint it would have as a cut of the goal's own under the same id", as_own[:16])
# A challenge's export names its module, and the module is named after the id. So the same cut under another id is another challenge.
said(X4.get("given_same") and X4["given_same"] != F["cut_fingerprints"][found["cuts"][0]], "given cuts: and not the one of the goal's own cut that says the same under another id", str(X4.get("given_same"))[:16])
said(X4.get("given_turned") and X4["given_turned"] != X4.get("given_same"), "given cuts: with its children in another order it has a different one", str(X4.get("given_turned"))[:16])
said(X4.get("given_other_name") and X4["given_other_name"] not in (X4.get("given_same"), X4.get("given_turned")), "given cuts: under another theorem's name it has a different one again", str(X4.get("given_other_name"))[:16])
said(no4 == {"given_unknown": "unreadable", found["cuts"][0]: "unreadable"} and sorted(X4) == ["given_other_name", "given_same", "given_turned"], "given cuts: an unknown child, and the id of a cut of the goal's own, are refused by name", str(no4))
# What the challenge job of a check does for the same given cut, in a copy of the goal with its answers.
theirs4 = judge.make_challenge(copy(), "given_turned", "cut", os.path.join(tmp, "c%d" % n), cut=GIVEN[1])["fingerprint"]
said(X4.get("given_turned") == theirs4, "given cuts: each has the hash a check's challenge job gives for it", theirs4[:16])
R4 = G.report(outputs(F4, GIVEN), BOTH, B)
said(R4["outcome"] == "passed" and R4["extra_cuts"] == {"fingerprints": X4, "refused": F4["extra_cuts_refused"]} and R4["fingerprints"] == F["fingerprints"], "report: passed, with what was found of the cuts that were given", "%d with a fingerprint, %d refused" % (len(X4), len(no4)))
R4 = G.report(dict(outputs(F4, GIVEN), EXTRA=json.dumps({})), BOTH, B)
said((R4["outcome"], R4["reason_code"]) == ("fault", "fingerprints_output"), "report: a fault when what was found of a given cut did not arrive", "%s %s" % (R4["outcome"], R4["reason_code"]))

# A check that is asked to keep to some problems. `kid` is the first child of the goal's first cut, and `first`, whose
# statement was taken away above, is a problem that no cut names beside `kid`.
kid = T["children"][0]; naming = lambda i: sorted(c for c in found["cuts"] if i in [judge.manifest(SOURCE, "cuts", c)["parent"]] + judge.manifest(SOURCE, "cuts", c)["children"])
part = lambda F_, ids: (F_["fingerprints"] == {i: F["fingerprints"][i] for i in ids} and F_["negation_fingerprints"] == {i: F["negation_fingerprints"][i] for i in ids if i in found["settle"]}
                        and F_["cut_fingerprints"] == {c: F["cut_fingerprints"][c] for i in ids for c in naming(i)})
if first == kid or set(naming(first)) & set(naming(kid)) or not naming(kid): sys.exit("this test needs a first problem that shares no cut with the first child of the first cut")
F5 = G.fingerprints(copy(bare=True), 3000, (), [kid])
said(F5["state"] == "passed" and part(F5, [kid]) and len(F5["cut_fingerprints"]) == len(naming(kid)) < len(found["problems"]),
     "only: one problem named: its challenge and those of the cuts that name it, each with the fingerprint it has in a check of the whole goal", "%s | %s" % (F5["state"], F5["message"]))
two = [found["settle"][0], kid]
F6 = G.fingerprints(copy(bare=True), 3000, (), two)
said(F6["state"] == "passed" and part(F6, two) and sorted(F6["negation_fingerprints"]) == [found["settle"][0]], "only: a problem to settle named beside it: its negation's challenge too", "%s | %s" % (F6["state"], F6["message"]))


def without_statement():
    d = copy(bare=True); path_ = os.path.join(d, "proving-ground", "problems", first + ".toml")
    open(path_, "w", encoding="utf-8").write(text.replace('"%s"' % name, '"%s.NoSuchStatement"' % name)); return d


F7 = G.fingerprints(without_statement(), 3000, (), [kid])
said(F7["state"] == "passed" and part(F7, [kid]), "only: a statement that no longer exists, of a problem that was not named, is not met: the check passes", "%s %s" % (F7["state"], F7["reason_code"]))
F8 = G.fingerprints(without_statement(), 3000, (), [kid, first])
said((F8["state"], F8["reason_code"]) == ("failed", "challenge_does_not_build") and not any(F8[m] for m in G.MAPS), "only:   and named, it fails the check, with no fingerprint", "%s %s" % (F8["state"], F8["reason_code"]))
d9 = copy(bare=True); F9 = G.fingerprints(d9, 3000, (), [kid, "no_such_problem"])
said((F9["state"], F9["reason_code"]) == ("failed", "only_names_no_problem") and not any(F9[m] for m in G.MAPS) and not os.path.exists(os.path.join(d9, ".lake")),
     "only: a name that is no problem of the goal fails the check before anything is built", "%s %s | %s" % (F9["state"], F9["reason_code"], F9["message"][:70]))
SKIP = dict(BOTH, build="skipped"); asked = lambda F_, ids: dict(outputs(F_), ONLY=json.dumps(ids), BUILD="skip")
R5 = G.report(asked(F5, [kid]), SKIP, None)
said(R5["outcome"] == "passed" and R5.get("only") == [kid] and R5["fingerprints"] == F5["fingerprints"] and R5["cut_fingerprints"] == F5["cut_fingerprints"] and R5.get("plain_build") == {"skipped": True},
     "report: passed, and it says which problems the check kept to", str(R5.get("only")))
R5 = G.report(asked(F, [kid]), SKIP, None)
said((R5["outcome"], R5["reason_code"]) == ("fault", "fingerprints_output") and not R5["fingerprints"] and R5.get("only") == [kid], "report: a fault when one problem was named and the fingerprints of the whole goal arrived", "%s %s" % (R5["outcome"], R5["reason_code"]))
R5 = G.report(asked(F9, [kid, "no_such_problem"]), SKIP, None)
said((R5["outcome"], R5["reason_code"]) == ("failed", "only_names_no_problem") and not R5["fingerprints"], "report: failed, with no fingerprint, when a name is no problem of the goal", R5["message"][:70])

F3 = G.fingerprints(copy(), 3000)
said((F3["state"], F3["reason_code"]) == ("fault", "answers_present"), "fingerprints: a goal that still holds its answers is not touched", "%s %s" % (F3["state"], F3["reason_code"]))

R = G.report(outputs(F), BOTH, B)
said(R["outcome"] == "passed" and R["fingerprints"] == F["fingerprints"] and R["not_building"] == [] and "fault_kind" not in R and R["judge"]["lean"], "report: passed, with the fingerprints and no file listed", R["judge"]["lean"])
R = G.report(outputs(F), BOTH, B2)
said(R["outcome"] == "passed" and R["not_building"] == [victim], "report: passed, with the answer that does not build listed", str(R["not_building"]))
# The plain build left out: the same fingerprints, no answer named, and the report says that none was built.
R = G.report(dict(outputs(F), BUILD="skip"), dict(BOTH, build="skipped"), None)
said(R["outcome"] == "passed" and R["fingerprints"] == F["fingerprints"] and R["not_building"] == [] and R.get("plain_build") == {"skipped": True}, "report: passed with the same fingerprints when the plain build is left out, and it says so", str(R.get("plain_build")))
R = G.report(dict(outputs(F), BUILD="skip"), BOTH, B2)
said((R["outcome"], R["reason_code"]) == ("fault", "build_job") and not R["fingerprints"], "report: a fault when the build was to be left out and its job ran", "%s %s" % (R["outcome"], R["reason_code"]))
R = G.report(outputs(F2), BOTH, B)
said(R["outcome"] == "failed" and R["reason_code"] == "challenge_does_not_build" and not R["fingerprints"] and not R["not_building"], "report: failed, with no fingerprint, when a statement no longer exists", R["message"][:70])

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
