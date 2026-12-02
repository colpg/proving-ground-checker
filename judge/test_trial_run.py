"""test_trial_run.py --goal DIR

Runs the trial of a cut proposal through the three steps of a check, for real and on one machine: the `challenge`,
`answer` and `verdict` commands of judge.py, each called as the check workflow calls it, each of the first two on a
copy of the goal template of its own from which every challenge and every answer has been taken out, as the workflow
takes them out. The bundles are put together from the corpus's own files. It checks that:

  - a sound trial is accepted, and the verdict says which cut it tried and gives the challenge's fingerprint;
  - a trial whose implication is `sorry` is rejected by the judge;
  - a trial whose statements do not build, one whose new child's statement the statements do not declare, and one
    whose library the form screen refuses are each rejected for that, though the challenge step failed: the answer
    step names the reason, and the verdict is no fault;
  - a challenge step that failed is a fault when the answer step exported;
  - a goal that still holds its challenges and its answers stops both steps, and that is a fault and no rejection;
  - a challenge whose theorem does not have the expected type in its export is rejected by the verdict step as
    `challenge_altered`, though the answer step's report says `exported`. That challenge is made here with the form
    screen off, which no command of judge.py can do.

The corpus judges the same trials through the judge's own functions. This file is the test of the three commands and
of what they hand each other.

Runs `lake` and `bwrap`, and writes copies of the goal into a temporary directory that it removes. It is meant for a
machine that is thrown away afterwards; PG_JUDGE_NO_SANDBOX=1 runs it without a sandbox, on files one wrote oneself.
Run it with: python3 judge/test_trial_run.py --goal <a checkout of the goal template>"""
import argparse, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import judge  # noqa: E402

ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False); ap.add_argument("--goal", required=True)
A = ap.parse_args(); SOURCE = os.path.abspath(A.goal); tmp = tempfile.mkdtemp(prefix="pg-trial-run-"); wrong = 0; n = 0
CORPUS = os.path.join(os.path.dirname(HERE), "corpus")
ENTRY = {e["file"]: e for e in json.load(open(os.path.join(CORPUS, "corpus.json"), encoding="utf-8"))["answers"] if e["kind"] == "cut_trial"}
JUDGE = [sys.executable, os.path.join(HERE, "judge.py")]


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-88s %s" % ("ok" if good else "WRONG", label, note), flush=True)


def copy(bare=True):
    """A copy of the goal; `bare` takes every challenge and every answer out, as the check workflow does for a trial."""
    global n
    n += 1; d = os.path.join(tmp, "g%d" % n)
    shutil.copytree(SOURCE, d, symlinks=True, ignore=shutil.ignore_patterns(".git"))
    for sub in judge.TAKEN_OUT if bare else (): shutil.rmtree(os.path.join(d, sub), ignore_errors=True)
    return d


def bundle(e):
    """A trial's bundle from the corpus's files, as whoever serves it puts it together."""
    return json.dumps({k: open(os.path.join(CORPUS, e["bundle"][k]), "rb").read().decode("utf-8") if e["bundle"][k] else None for k in judge.BUNDLE}).encode("utf-8")


def options(e):
    """What the check workflow hands every step of a trial from its inputs."""
    c = e["cut"]
    return ["--kind", "cut_trial", "--problem", e["problem"], "--cut-parent", c["parent"], "--cut-children", ",".join(c["children"]), "--cut-theorem", c["theorem"], "--new-children", json.dumps(c["new_children"])]


def verdict(d, e, sha, jobs, fingerprint, plan):
    """The verdict step, as the workflow calls it: the plan and the fingerprint are the challenge job's outputs."""
    open(os.path.join(d, "plan.json"), "w", encoding="utf-8").write(plan)
    v = subprocess.run(JUDGE + ["verdict", "--plan", os.path.join(d, "plan.json"), "--fingerprint", fingerprint, "--challenge", os.path.join(d, "challenge", "challenge.ndjson"), "--answer-dir", os.path.join(d, "answer"),
                                "--jobs", jobs, "--submission", "selftest", "--answer-sha256", sha, "--budget", "300"] + options(e), capture_output=True, text=True)
    return json.loads(v.stdout) if v.returncode == 0 and v.stdout.strip().startswith("{") else {"outcome": "NO VERDICT", "message": (v.stderr or v.stdout)[-300:]}


def check(label, bare=True):
    """One check of a trial: the challenge step and the answer step, each on its own copy of the goal, and the verdict
    step on what they handed over. Returns (the verdict, the challenge job's outputs, the answer step's report, where)."""
    global n
    n += 1; e = ENTRY[label]; d = os.path.join(tmp, "check%d" % n); os.makedirs(d); raw = bundle(e); sha = judge.sha(raw)
    bf = os.path.join(d, "bundle.json"); open(bf, "wb").write(raw); outputs = os.path.join(d, "outputs.txt"); open(outputs, "w").close()
    c = subprocess.run(JUDGE + ["challenge", "--goal", copy(bare), "--out", os.path.join(d, "challenge"), "--bundle", bf, "--answer-sha256", sha] + options(e), capture_output=True, text=True, env=dict(os.environ, GITHUB_OUTPUT=outputs))
    given = dict(l.split("=", 1) for l in open(outputs, encoding="utf-8").read().split("\n") if "=" in l)
    a = subprocess.run(JUDGE + ["answer", "--goal", copy(bare), "--out", os.path.join(d, "answer"), "--answer", bf, "--answer-sha256", sha, "--budget", "300"] + options(e), capture_output=True, text=True)
    try: report = json.load(open(os.path.join(d, "answer", "answer.json"), encoding="utf-8"))
    except (OSError, ValueError): report = {"state": "NO REPORT", "message": a.stderr[-300:]}
    jobs = "challenge=%s,answer=%s" % ("success" if c.returncode == 0 else "failure", "success" if a.returncode == 0 else "failure")
    V = verdict(d, e, sha, jobs, given.get("fingerprint", ""), given.get("plan", ""))
    print("      %-40s %-34s the answer step: %s %s" % (label, jobs, report.get("state"), report.get("reason_code", "")), flush=True)
    return V, given, report, (d, e, sha)


got = lambda V: (V.get("outcome"), V.get("reason_code"), V.get("fault_kind"), V.get("decided_by"))
note = lambda V: "%s %s | %s" % (V.get("outcome"), V.get("reason_code"), " ".join(str(V.get("message", "")).split())[:70])

V, given, report, sound = check("trial: a library with a definition"); e = ENTRY["trial: a library with a definition"]
said(got(V) == ("accepted", "accepted", None, "verdict job") and V["controls"]["good"][0] == "accepted" and V["controls_after"]["good"][0] == "accepted", "a sound trial is accepted, by the judge, with the controls passing before and after", note(V))
said(V.get("answer_kind") == "cut_trial" and V.get("problem") == e["problem"] and V.get("cut") == judge.given_trial(e["problem"], e["cut"]["parent"], e["cut"]["children"], e["cut"]["theorem"], e["cut"]["new_children"]),
     "  and the verdict says which cut it tried: the parent, the children, the theorem and the new children", json.dumps(V.get("cut"))[:70])
said(V.get("fingerprint") == given.get("fingerprint") == judge.sha_file(os.path.join(sound[0], "challenge", "challenge.ndjson")) and not os.path.exists(os.path.join(sound[0], "answer", "challenge.ndjson")),
     "  and gives the fingerprint of the challenge step's export, the answer step having handed on none of its own", str(V.get("fingerprint"))[:16])

V, _, report, _ = check("trial: an implication that is sorry")
said(got(V) == ("rejected", "illegal_axiom", None, "verdict job") and report.get("state") == "exported", "a trial whose implication is `sorry` is rejected by the judge", note(V))

for label, code in (("trial: statements that do not build", "statements_do_not_build"), ("trial: a new child the statements lack", "statements_do_not_build"), ("trial: a library with a notation", "runs_code")):
    V, given, report, _ = check(label)
    said(got(V) == ("rejected", code, None, "answer job") and V["jobs"] == {"challenge": "failure", "answer": "success"} and not given.get("fingerprint") and V.get("fingerprint") is None,
         "%s: rejected as %s, though the challenge step failed" % (label[7:], code), note(V))
    said(V.get("cut") == ENTRY[label]["cut"] and V.get("problem") == ENTRY[label]["problem"] and V["controls"]["good"][0] == "accepted" and V["controls_after"]["good"][0] == "accepted" and report["controls_after"]["good"][0] == "accepted",
         "  and the verdict still says which cut it tried, with the controls passing in both steps")

# The sound trial once more, as if its challenge job had not finished: the answer step exported, so nothing explains it.
d, e, sha = sound
V = verdict(d, e, sha, "challenge=failure,answer=success", "", "")
said(got(V) == ("fault", "challenge_job", "machine", None), "a challenge step that failed is a fault when the answer step exported", note(V))

V, given, report, _ = check("trial: a library with a definition", bare=False)
said(got(V) == ("fault", "challenge_job", "machine", None) and report.get("state") == "fault" and report.get("reason_code") == "goal" and "still holds" in str(report.get("message")) and not given.get("fingerprint"),
     "a goal that still holds its challenges and its answers stops both steps, and that is a fault", "the answer step: %s" % str(report.get("message"))[:60])

# A challenge whose theorem has another type in its export. The form screen refuses the library that makes it, and no
# command of judge.py turns the screen off: so it is made here, by the challenge step's own function.
label = "trial: that notation, the screen off"; e = ENTRY[label]; raw = bundle(e); sha = judge.sha(raw); n += 1; d = os.path.join(tmp, "check%d" % n); os.makedirs(os.path.join(d, "answer"))
trial = judge.given_trial(e["problem"], e["cut"]["parent"], e["cut"]["children"], e["cut"]["theorem"], e["cut"]["new_children"])
p = judge.make_challenge(copy(), e["problem"], "cut_trial", os.path.join(d, "challenge"), cut=trial, bundle=raw, screen_code=False)
plan = json.dumps({x: p[x] for x in ("problem", "answer_kind", "challenge_module", "solution_module", "theorem", "axioms", "fingerprint", "cut", "trial")})
# An answer job that says all went well, and hands over an export in which the theorem has the challenge's type.
json.dump({"kind": "proving-ground.answer-report.v1", "state": "exported", "answer_sha256": sha, "export_bytes": p["export_bytes"], "seconds": 1.0}, open(os.path.join(d, "answer", "answer.json"), "w"))
shutil.copy(os.path.join(d, "challenge", "challenge.ndjson"), os.path.join(d, "answer", "solution.ndjson"))
V = verdict(d, e, sha, "challenge=success,answer=success", p["fingerprint"], plan)
said(got(V) == ("rejected", "challenge_altered", None, "verdict job") and V["controls"]["good"][0] == "accepted" and V["controls_after"]["good"][0] == "accepted" and "kernels" not in V["judge"],
     "a challenge whose theorem has another type in its export is challenge_altered, and the judge is not asked", note(V))
rep = judge.build_answer(copy(), e["problem"], "cut_trial", raw, 300, os.path.join(d, "own"), cut=trial, screen_code=False)
said((rep["state"], rep.get("reason_code")) == ("rejected", "challenge_altered") and os.listdir(os.path.join(d, "own")) == [], "  and the answer step, with the screen off, stops at the same type and builds no implication", rep.get("message", "")[:70])

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
