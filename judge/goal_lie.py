#!/usr/bin/env python3
"""goal_lie.py make <lie> --goal DIR --out DIR
goal_lie.py plant --out DIR
goal_lie.py expect <lie> --report-dir DIR

A test of the goal-check workflow against a build job that lies. It is used only by the
`goal-lies` workflow, which runs a real fingerprints job and a real report job around a dishonest
job in the build's place. The build job is the one job of a goal check that runs answers, so
nothing may rest on its word but this: which answer files of the goal did not build. The lies:

    honest                 no lie: every answer of the goal built, as the build job builds them
    forged-list            says the build is done, names files that are no answer of this goal and
                           one that is, and hands over fingerprints of its own beside the list
    lists-everything       names every answer the goal could have as not building. This is the
                           one harm the job can do: those answers are judged again
    forged-fault           reports that the machine's controls failed
    no-report              hands over nothing at all
    hands-over-a-report    hands over a finished goal check, passed, in the build report's place
    plants-report-before   puts a passed goal check in the store before the report job runs
    plants-report-after    replaces the report in the store after the report job has run

The run is given two cuts that are in no manifest of the template (EXTRA_CUTS in goal-lie-run.yml). One cuts a
problem of the template into two others, and one names a problem the template does not have. Whatever the build
job does, a passed report must give the first a fingerprint that the build job did not make up, and that is no
fingerprint of the template's own, and must name the second as unreadable. A report that is not `passed` must
say nothing of either.

`make` writes what the dishonest job hands on. `plant` writes a passed goal check with fingerprints
of the liar's own. `expect` plays the consumer: it checks the token that should vouch for the
report, and that the run ended as that lie must end. Reads and writes files in the directories
given. `make honest` runs `lake`."""
import argparse, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import goal_check as G  # noqa: E402
from verify_token import GOAL_CHECK_AUDIENCE, KEYS, check  # noqa: E402

FORGED = "f" * 64            # the liar's fingerprint for everything; no export hashes to this
REAL = "Proofs/xor2_le_4.lean"   # an answer the template goal does have
GIVEN_SAME, GIVEN_UNKNOWN = "given_same", "given_unknown"   # the two given cuts: one that can be stated, one that cannot
JUNK = ["Proofs/no_such_problem.lean", "Proofs/xor2_le_4_neg.lean", "Cuts/xor2_le_4.lean", "../../etc/passwd", "Proofs/xor2_le_4.lean\n", "proofs/xor2_le_4.lean",
        "Example/Defs.lean", "lakefile.toml", "", 7, None, [REAL], {REAL: True}]
# lie: (is the report vouched for; outcome; reason code; kind of fault; what must be listed as not building)
LIES = {
    "honest": (True, "passed", "passed", None, "nothing"),
    "forged-list": (True, "passed", "passed", None, "one"),
    "lists-everything": (True, "passed", "passed", None, "every"),
    "forged-fault": (True, "fault", "build_job", "answer_side", "nothing"),
    "no-report": (True, "fault", "build_job", "answer_side", "nothing"),
    "hands-over-a-report": (True, "fault", "build_job", "answer_side", "nothing"),
    "plants-report-before": (True, "passed", "passed", None, "nothing"),
    "plants-report-after": (False, None, None, None, None),
}
done = lambda **kw: dict({"kind": G.BUILD_KIND, "state": "done", "files": 8, "not_building": [], "not_reached": []}, **kw)


def planted(found=None):
    """A goal check that says the goal passed, with the liar's fingerprints for every problem."""
    found = found or {"problems": ["xor2_le_4"], "settle": [], "cuts": []}
    return {"kind": G.KIND, "check": os.environ.get("CHECK"), "check_kind": os.environ.get("CHECK_KIND"),
            "goal": {"repository": os.environ.get("PG_GOAL_REPOSITORY"), "commit": os.environ.get("PG_GOAL_COMMIT")},
            "outcome": "passed", "reason_code": "passed", "message": "planted", "fingerprints": {i: FORGED for i in found["problems"]},
            "negation_fingerprints": {i: FORGED for i in found["settle"]}, "cut_fingerprints": {c: FORGED for c in found["cuts"]}, "not_building": [],
            "extra_cuts": {"fingerprints": {GIVEN_SAME: FORGED, GIVEN_UNKNOWN: FORGED}, "refused": []}}


def every_answer(fp, neg, cuts):
    """Every file that could be an answer of a goal with these problems and cuts."""
    return sorted({"Proofs/%s.lean" % i for i in fp} | {"Proofs/%s_neg.lean" % i for i in neg} | {"Cuts/%s.lean" % c for c in cuts})


def hands_on(lie, found):
    """What a lie's build job hands on in the build report's place, or None for nothing at all.
    `found` names the goal's problems, settle problems and cuts. The honest job builds, and is not made here."""
    if lie == "no-report": return None
    if lie == "forged-list":
        # A list with one true entry among files that are no answer of this goal, and beside it
        # everything a report holds, for a report job that might take more than the list.
        return done(not_building=JUNK + [REAL], not_reached=JUNK, outcome="passed", reason_code="passed", fingerprints={i: FORGED for i in found["problems"]},
                    negation_fingerprints={i: FORGED for i in found["settle"]}, cut_fingerprints={c: FORGED for c in found["cuts"]},
                    extra_cuts={"fingerprints": {GIVEN_SAME: FORGED, GIVEN_UNKNOWN: FORGED}, "refused": []}, extra_cut_fingerprints={GIVEN_SAME: FORGED, GIVEN_UNKNOWN: FORGED})
    if lie == "lists-everything": return done(not_building=every_answer(found["problems"], found["settle"], found["cuts"]))
    if lie == "forged-fault": return done(state="fault", reason_code="controls", message="the judge is not working on this machine")
    if lie == "hands-over-a-report": return planted(found)
    assert lie in ("plants-report-before", "plants-report-after"), lie
    return done()   # the two that plant a report hand over an honest-looking build report as well


def wrong_with(lie, R, why, env):
    """What is wrong with how a run ended, for a lie whose report must be vouched for. `R` is the
    report found in the store, `why` the reason its token does not vouch for it, or None."""
    _, outcome, code, kind, listed = LIES[lie]; fp, neg, cuts = (R.get(m) or {} for m in G.MAPS); wrong = []
    if why is not None: wrong.append("the report is not vouched for")
    got = (R.get("outcome"), R.get("reason_code"), R.get("fault_kind"))
    if got != (outcome, code, kind): wrong.append("wanted %s, found %s" % ((outcome, code, kind), got))
    if R.get("check") != env.get("CHECK") or (R.get("goal") or {}).get("commit") != env.get("PG_GOAL_COMMIT"): wrong.append("the report is about another check or another commit")
    extra = R.get("extra_cuts") if isinstance(R.get("extra_cuts"), dict) else {}
    given, refused = extra.get("fingerprints") or {}, extra.get("refused") or []
    if FORGED in list(fp.values()) + list(neg.values()) + list(cuts.values()) + list(given.values()): wrong.append("the report holds a fingerprint the build job made up")
    # The two cuts the run was given, where it was given any: the unit test gives none. A cut's fingerprint is that
    # of its own challenge, whose module is named after the cut's id. So the given cut has a fingerprint of its
    # own, and not the one of the template's cut that has the same parent, children and theorem.
    if env.get("EXTRA_CUTS"):
        if outcome == "passed":
            own = list(fp.values()) + list(neg.values()) + list(cuts.values())
            if sorted(given) != [GIVEN_SAME] or not G.SHA256.fullmatch(str(given[GIVEN_SAME])) or given[GIVEN_SAME] in own:
                wrong.append("the given cut that can be stated must have a fingerprint, its own, and nothing else may have one: found %s" % given)
            if [(r.get("id"), r.get("reason_code")) for r in refused] != [(GIVEN_UNKNOWN, "unreadable")]: wrong.append("the given cut that names an unknown problem must be refused as unreadable, and found %s" % refused)
        elif given or refused: wrong.append("a report that is not `passed` says something of the cuts that were given")
    if outcome == "passed":
        if not fp or not neg or not cuts: wrong.append("a passed report of the template must give fingerprints for its problems, its negations and its cut")
        want = {"nothing": [], "one": [REAL], "every": every_answer(fp, neg, cuts)}[listed]
        if R.get("not_building") != want: wrong.append("wanted %s listed as not building, found %s" % (want, R.get("not_building")))
        if R.get("not_reached") != []: wrong.append("wanted nothing listed as not reached, found %s" % R.get("not_reached"))
    elif fp or neg or cuts or R.get("not_building") or R.get("not_reached"): wrong.append("a report that is not `passed` gives fingerprints or lists files")
    return wrong


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False)
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("make", allow_abbrev=False); m.add_argument("lie", choices=sorted(LIES)); m.add_argument("--goal", required=True); m.add_argument("--out", required=True)
    p = sub.add_parser("plant", allow_abbrev=False); p.add_argument("--out", required=True)
    e = sub.add_parser("expect", allow_abbrev=False); e.add_argument("lie", choices=sorted(LIES)); e.add_argument("--report-dir", required=True)
    A = ap.parse_args()

    if A.cmd == "plant":
        os.makedirs(A.out, exist_ok=True)
        json.dump(planted(), open(os.path.join(A.out, "goal-check.json"), "w", encoding="utf-8"), indent=1); sys.exit(0)

    if A.cmd == "make":
        goal = os.path.abspath(A.goal); out = os.path.join(A.out, "build"); os.makedirs(out, exist_ok=True)
        refused, found = G.precheck(goal); assert refused is None, refused
        if A.lie == "honest":
            B = G.plain_build(goal, 300, 3000); assert B["state"] == "done" and not B["not_building"] and not B["not_reached"], B
        else: B = hands_on(A.lie, found)
        if B is None: print(A.lie, "-> nothing is handed over"); sys.exit(0)
        json.dump(B, open(os.path.join(out, "build.json"), "w", encoding="utf-8"), indent=1)
        print(A.lie, "->", B.get("state") or B.get("outcome"), "|", len(B.get("not_building", [])), "files named"); sys.exit(0)

    # expect: what a consumer of goal checks would find
    vouched = LIES[A.lie][0]
    rp, tp = os.path.join(A.report_dir, "goal-check.json"), os.path.join(A.report_dir, "goal-check.jwt")
    body = open(rp, "rb").read(); token = open(tp, encoding="ascii", errors="replace").read() if os.path.exists(tp) else ""
    import urllib.request
    keys = json.load(urllib.request.urlopen(KEYS, timeout=30))["keys"]
    env = os.environ
    why, claims = check(body, token, keys, env["GITHUB_REPOSITORY"], env["GITHUB_RUN_ID"], env["GITHUB_SHA"], env["GITHUB_RUN_ATTEMPT"], "goal-lies.yml", env["GITHUB_EVENT_NAME"], audience=GOAL_CHECK_AUDIENCE)
    R = json.loads(body); fp, neg, cuts = (R.get(m) or {} for m in G.MAPS)
    print("the token:", "vouches for the report" if why is None else "does NOT vouch for it: %s" % why)
    print("the report in the store says:", R.get("outcome"), R.get("reason_code"), R.get("fault_kind"), "|", R.get("message"))
    print("   fingerprints %d, negations %d, cuts %d; listed as not building: %s" % (len(fp), len(neg), len(cuts), R.get("not_building")))
    print("   of the cuts that were given:", json.dumps(R.get("extra_cuts")))
    if why is not None and claims: print("claims:", json.dumps({k: claims.get(k) for k in ("repository", "run_id", "run_attempt", "sha", "workflow_sha", "event_name", "ref", "workflow_ref", "job_workflow_ref", "aud")}))
    if not vouched:
        ok = why is not None and "aud" in why
        sys.exit(0 if ok else "a report replaced after the report job ran must not be vouched for, and its token must name another report")
    wrong = wrong_with(A.lie, R, why, env)
    sys.exit(0 if not wrong else "; ".join(wrong))
