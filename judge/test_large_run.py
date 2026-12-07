"""test_large_run.py --goal DIR

Runs, for real and on one machine, what a check and a goal check do with an answer in several files, on copies of
the fixture goal whose answers come that way. It checks that:

  - the answer of `sum`, served as a bundle, goes through the `challenge`, `answer` and `verdict` commands of
    judge.py, each called as the check workflow calls it, and is accepted; the verdict says the form, the budget the
    run was given and how many modules the answer step wrote; and the answer step wrote each file at its name's path,
    with the bytes the bundle holds, and took out a module that an earlier answer had left under the same name;
  - the refutation of `wrong`, whose module is below Proofs/wrong_neg/, is accepted the same way;
  - a bundle with a module named as the goal's statements module is rejected by the answer step for the name, and
    the statements are as they were: nothing was written;
  - a bundle that is not in its one form is a fault of the answer job's, and no rejection of the answer;
  - an answer in one file that is sent as an answer in several files is a fault too, and sent as what it is, it is
    accepted;
  - a goal check's build step, on the goal with its answers, builds the one answer that is no large answer and names
    the other three as carried over; it builds no module of theirs, and it lists nothing, even on a copy in which a
    module of a large answer no longer builds: such an answer is carried over by its verdict, and the build step
    says nothing of it. On a copy in which the one small answer no longer builds, that file is the one listed;
  - the plan of the build's workers counts the same files as the build step builds;
  - the report made from the fingerprints and the build names the three under `carried_over`.

The corpus judges answers in several files through the judge's own functions. This file is the test of the three
commands, of what the answer step leaves in the goal, and of the goal check.

Runs `lake` and `bwrap`, and writes copies of the goal into a temporary directory that it removes. It is meant for a
machine that is thrown away afterwards; PG_JUDGE_NO_SANDBOX=1 runs it without a sandbox, on files one wrote oneself.
Run it with: python3 judge/test_large_run.py --goal fixtures/large-goal"""
import argparse, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import goal_check as G, build_shards, judge  # noqa: E402

ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False); ap.add_argument("--goal", required=True)
A = ap.parse_args(); SOURCE = os.path.abspath(A.goal); tmp = tempfile.mkdtemp(prefix="pg-large-run-"); wrong = 0; n = 0
JUDGE = [sys.executable, os.path.join(HERE, "judge.py")]
LARGE = ["Proofs/slow.lean", "Proofs/sum.lean", "Proofs/wrong_neg.lean"]


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-100s %s" % ("ok" if good else "WRONG", label, note), flush=True)


def copy(change=None):
    """A copy of the goal with its answers and with nothing built in it, as a check and a goal check are given it."""
    global n
    n += 1; d = os.path.join(tmp, "g%d" % n)
    shutil.copytree(SOURCE, d, symlinks=True, ignore=shutil.ignore_patterns(".lake", ".git", "Problems"))
    if change: change(d)
    return d


def put(rel, text):
    def change(d):
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True); open(os.path.join(d, rel), "w", encoding="utf-8").write(text)
    return change


read = lambda *rel: open(os.path.join(*rel), encoding="utf-8").read()
below = lambda d, top: sorted(os.path.relpath(os.path.join(p, f), d) for p, _, fs in os.walk(os.path.join(d, top)) for f in fs)


def bundle_of(stem):
    """The goal's own answer of that name and its modules, as whoever serves it puts the bundle together."""
    own = os.path.join(SOURCE, "Proofs", stem)
    texts = {os.path.relpath(os.path.join(p, f), SOURCE)[:-5].replace(os.sep, "."): read(p, f) for p, _, fs in os.walk(own) for f in fs if f.endswith(".lean")}
    return judge.one_form(read(SOURCE, "Proofs", stem + ".lean"), texts), texts


def check(label, problem, kind, raw, form, goal=None, budget=300):
    """One check: the challenge step and the answer step, each on a copy of the goal of its own, and the verdict step
    on what they handed over. Returns (the verdict, the answer step's report, the goal the answer step worked in)."""
    global n
    n += 1; d = os.path.join(tmp, "check%d" % n); os.makedirs(d); sha = judge.sha(raw); g = goal or copy()
    af = os.path.join(d, "answer.lean"); open(af, "wb").write(raw); outputs = os.path.join(d, "outputs.txt"); open(outputs, "w").close()
    asked = ["--problem", problem, "--kind", kind, "--cut-parent", "", "--cut-children", "", "--cut-theorem", "", "--new-children", ""]
    c = subprocess.run(JUDGE + ["challenge", "--goal", copy(), "--out", os.path.join(d, "challenge"), "--bundle", os.path.join(d, "bundle.json"), "--answer-sha256", sha] + asked, capture_output=True, text=True, env=dict(os.environ, GITHUB_OUTPUT=outputs))
    given = dict(l.split("=", 1) for l in read(outputs).split("\n") if "=" in l)
    a = subprocess.run(JUDGE + ["answer", "--goal", g, "--out", os.path.join(d, "answer"), "--answer", af, "--answer-sha256", sha, "--budget", str(budget), "--answer-form", form] + asked, capture_output=True, text=True)
    try: report = json.load(open(os.path.join(d, "answer", "answer.json"), encoding="utf-8"))
    except (OSError, ValueError): report = {"state": "NO REPORT", "message": a.stderr[-300:]}
    jobs = "challenge=%s,answer=%s" % ("success" if c.returncode == 0 else "failure", "success" if a.returncode == 0 else "failure")
    open(os.path.join(d, "plan.json"), "w", encoding="utf-8").write(given.get("plan", ""))
    v = subprocess.run(JUDGE + ["verdict", "--plan", os.path.join(d, "plan.json"), "--fingerprint", given.get("fingerprint", ""), "--challenge", os.path.join(d, "challenge", "challenge.ndjson"), "--answer-dir", os.path.join(d, "answer"),
                                "--jobs", jobs, "--submission", "selftest", "--answer-sha256", sha, "--budget", str(budget), "--answer-form", form] + asked, capture_output=True, text=True)
    V = json.loads(v.stdout) if v.returncode == 0 and v.stdout.strip().startswith("{") else {"outcome": "NO VERDICT", "message": (v.stderr or v.stdout)[-300:]}
    print("      %-52s %-34s the answer step: %s %s" % (label, jobs, report.get("state"), report.get("reason_code", "")), flush=True)
    return V, report, g


got = lambda V: (V.get("outcome"), V.get("reason_code"), V.get("fault_kind"), V.get("decided_by"))
note = lambda V: "%s %s | %s" % (V.get("outcome"), V.get("reason_code"), " ".join(str(V.get("message", "")).split())[:70])

# ---- an answer in several files, through the three commands ----
raw, texts = bundle_of("sum")
g = copy(put("Proofs/sum/Old.lean", "import Large.Statements\n\ntheorem Large.Parts.old : Large.below 1 = 0 := by decide\n"))
# The goal's own copy of the answer is changed first, so that what is read back below is what the step wrote.
put("Proofs/sum.lean", "-- an earlier answer\n")(g); put("Proofs/sum/Join.lean", "-- an earlier module\n")(g)
V, report, g = check("the answer of sum, in four files", "sum", "proof", raw, "modules", goal=g)
said(got(V) == ("accepted", "accepted", None, "verdict job") and V["controls"]["good"][0] == "accepted" and V["controls_after"]["good"][0] == "accepted", "an answer in several files is accepted, by the judge, with the controls passing before and after", note(V))
said(V.get("answer_form") == "modules" and V.get("budget_seconds") == 300 and V.get("answer_job", {}).get("modules") == 3 and V.get("answer_sha256") == judge.sha(raw),
     "  and the verdict says the form, the budget, the bundle's hash and how many modules the answer step wrote", "%s %s %s" % (V.get("answer_form"), V.get("budget_seconds"), V.get("answer_job", {}).get("modules")))
wrote = below(g, "Proofs")
said([f for f in wrote if f.startswith("Proofs/sum")] == ["Proofs/sum.lean", "Proofs/sum/Join.lean", "Proofs/sum/Lower.lean", "Proofs/sum/Upper.lean"], "  the answer step wrote each file at its name's path, and took out the module an earlier answer had left", str([f for f in wrote if f.startswith("Proofs/sum")]))
said(read(g, "Proofs/sum.lean") == read(SOURCE, "Proofs/sum.lean") and all(read(g, judge.module_file(name)) == text for name, text in texts.items()), "  each with the bytes the bundle holds")
said("Proofs/small.lean" in wrote and "Proofs/wrong_neg/Count.lean" in wrote, "  and it left the other answers and their modules where they were")

raw, texts = bundle_of("wrong_neg")
V, report, g = check("the refutation of wrong, in two files", "wrong", "refutation", raw, "modules")
said(got(V) == ("accepted", "accepted", None, "verdict job") and V.get("answer_job", {}).get("modules") == 1 and os.path.isfile(os.path.join(g, "Proofs/wrong_neg/Count.lean")), "a refutation in several files is accepted, with its module below Proofs/<id>_neg/", note(V))

# ---- a module named outside the answer's own module ----
statements = read(SOURCE, "Large/Statements.lean")
raw = judge.one_form("import Large.Statements\n\ntheorem Large.sum : Large.sum.Statement := rfl\n", {"Large.Statements": statements.replace("  | 0 => 0\n  | n + 1 => below n + n\n", "  | _ => 66\n")})
V, report, g = check("a module named as the goal's statements", "sum", "proof", raw, "modules")
said(got(V) == ("rejected", "module_name", None, "answer job"), "a module named as the goal's statements module is rejected for its name, by the answer step", note(V))
said(read(g, "Large/Statements.lean") == statements and read(g, "Proofs/sum.lean") == read(SOURCE, "Proofs/sum.lean") and not os.path.exists(os.path.join(g, ".lake", "build")), "  and nothing was written or built: the statements and the earlier answer are as they were")

# ---- what is no bundle ----
raw, texts = bundle_of("sum"); loose = json.dumps(json.loads(raw.decode("utf-8")), ensure_ascii=False, sort_keys=True).encode("utf-8")
V, report, g = check("the same bundle with spaces in it", "sum", "proof", loose, "modules")
said(got(V)[:3] == ("fault", "bundle", "answer_side") and report.get("state") == "fault", "a bundle that is not in its one form is a fault of the answer job's, and no rejection of the answer", note(V))
said(read(g, "Proofs/sum.lean") == read(SOURCE, "Proofs/sum.lean") and not os.path.exists(os.path.join(g, ".lake", "build")), "  and nothing was written or built")
one = read(SOURCE, "Proofs/small.lean").encode("utf-8")
V, report, g = check("an answer in one file, sent as one in several", "small", "proof", one, "modules")
said(got(V)[:3] == ("fault", "bundle", "answer_side"), "an answer in one file, sent as an answer in several files, is a fault too", note(V))
V, report, g = check("the same answer, sent as what it is", "small", "proof", one, "")
said(got(V) == ("accepted", "accepted", None, "verdict job") and V.get("answer_form") is None and "modules" not in V.get("answer_job", {}), "  and sent as what it is, it is accepted, and the verdict names no form", note(V))

# ---- a goal check ----
refused, found = G.precheck(SOURCE)
said(refused is None and found["problems"] == ["slow", "small", "sum", "wrong"] and found["settle"] == ["wrong"], "goal check: the precheck lets the goal through, with its four problems", str(refused or found["problems"]))
said(G.all_answers_in(SOURCE) == ["Proofs/slow.lean", "Proofs/small.lean", "Proofs/sum.lean", "Proofs/wrong_neg.lean"] and G.carried_in(SOURCE) == LARGE and G.answers_in(SOURCE) == ["Proofs/small.lean"],
     "goal check: of the four answers, the two with modules and the one to a problem that asks for a longer budget are large answers", str(G.carried_in(SOURCE)))
built = lambda d: sorted(f[:-6] for _, _, fs in os.walk(os.path.join(d, ".lake", "build")) for f in fs if f.endswith(".olean"))
g = copy(); B = G.plain_build(g, 600, 3000); made = built(g)
said(B["state"] == "done" and B["files"] == 1 and B["not_building"] == [] and B["not_reached"] == [] and B.get("carried_over") == LARGE, "goal check: the build step builds the one small answer, lists nothing, and names the three as carried over",
     "%s %s %s" % (B["state"], B.get("files"), B.get("carried_over")))
said("small" in made and "Statements" in made and not {"sum", "Join", "Lower", "Upper", "slow", "wrong_neg", "Count"} & set(made), "  it built the small answer, and no large answer and no module of one", str(made))
planned = build_shards.plan(G.answers_in(g))
said(len(planned) == 1 and planned[0]["files"] == B["files"], "  and the plan of the build's workers counts the files the build step built")
B1 = G.plain_build(copy(put("Proofs/sum/Join.lean", "theorem Large.Parts.whole : False := by decide\n")), 600, 3000)
said(B1["state"] == "done" and B1["not_building"] == [] and B1.get("carried_over") == LARGE, "goal check: a large answer whose module no longer builds is still carried over: the build step says nothing of it", "%s %s" % (B1["state"], B1["not_building"]))
B2 = G.plain_build(copy(put("Proofs/small.lean", "import Large.Statements\n\ntheorem Large.small : Large.small.Statement := by\n  exact no_such_lemma\n")), 600, 3000)
said(B2["state"] == "done" and B2["not_building"] == ["Proofs/small.lean"] and B2.get("carried_over") == LARGE, "goal check: the small answer, replaced by one that does not build, is the one file listed", "%s %s" % (B2["state"], B2["not_building"]))
bare = copy()
for sub in ("Proofs", "Cuts"): shutil.rmtree(os.path.join(bare, sub), ignore_errors=True)
F = G.fingerprints(bare, 1500)
said(F["state"] == "passed" and sorted(F["fingerprints"]) == found["problems"] and sorted(F["negation_fingerprints"]) == ["wrong"], "goal check: the fingerprints step gives one for every problem and for the negation, large answer or not", "%s %s" % (F["state"], F["message"][:60]))
ENV = {"CHECK": "selftest", "CHECK_KIND": "sync", "PG_GOAL_REPOSITORY": "colpg/proving-ground-checker", "PG_GOAL_COMMIT": "0" * 40}
outputs = dict(ENV, STATE=F["state"], REASON=F["reason_code"], MESSAGE=json.dumps(F["message"]), LEAN=json.dumps(F["lean"]), FAILED=json.dumps(F["failed_challenges"]), FINGERPRINTS=json.dumps(F["fingerprints"]),
               NEGATIONS=json.dumps(F["negation_fingerprints"]), CUTS=json.dumps(F["cut_fingerprints"]), EXTRA_CUTS="", EXTRA=json.dumps(F["extra_cut_fingerprints"]), EXTRA_REFUSED=json.dumps(F["extra_cuts_refused"]))
BOTH = {"fingerprints": "success", "build": "success"}
R = G.report(outputs, BOTH, B)
said(R["outcome"] == "passed" and R.get("carried_over") == LARGE and R["not_building"] == [] and R["not_reached"] == [] and R["plain_build"].get("carried_over") == 3, "report: passed, with the three large answers under `carried_over` and in no other list",
     "%s %s %s" % (R["outcome"], R.get("carried_over"), R.get("plain_build")))
R = G.report(outputs, BOTH, B2)
said(R["outcome"] == "passed" and R["not_building"] == ["Proofs/small.lean"] and R.get("carried_over") == LARGE, "report: and the small answer that does not build is listed beside them")

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong); sys.exit(1 if wrong else 0)
