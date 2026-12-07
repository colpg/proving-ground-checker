"""Checks the wiring of the workflows: that lie-run.yml still copies check.yml where it matters,
that goal-check.yml keeps the separation check.yml has, and that the names a consumer reads from
GitHub's record of a run are still the ones it was told.

The `lies` workflow tests what a check does when its answer job lies, on a copy of check.yml's
challenge and verdict jobs. If the copy drifted, that test would pass while the real workflow had
changed. This compares the parts the test rests on: which job may ask for an identity token, where
the verdict job takes the challenge's hash from, the steps that judge and that ask for the token,
and how the files that matter are uploaded.

The goal-check workflow is held to the same rules as the check workflow: one job may ask for a
token, what the report job believes reaches it as job outputs, nothing is interpolated into a
command, and the job that makes the fingerprints is given no answer.

The `goal-lies` workflow tests a goal check whose build job lies, on a copy of goal-check.yml's
fingerprints and report jobs, and that copy is compared with the original in the same way.
Run it with: python3 judge/test_wiring.py   (needs PyYAML)"""
import os, sys
import yaml

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
load = lambda name: yaml.safe_load(open(os.path.join(ROOT, ".github", "workflows", name), encoding="utf-8"))
check, lie = load("check.yml"), load("lie-run.yml")
SUFFIX = "-${{ inputs.lie }}"
wrong = 0


def same(label, a, b):
    global wrong
    good = a == b and a is not None; wrong += not good
    print("%-5s %s" % ("ok" if good else "WRONG", label))
    if not good: print("      check.yml:   %r\n      lie-run.yml: %r" % (a, b))


def step(job, starts=None, uses=None, name=None):
    """One step of a job: by how its name starts, or by the action it uses and the file it names."""
    for s in job["steps"]:
        if starts and str(s.get("name", "")).startswith(starts): return s
        if uses and str(s.get("uses", "")).startswith(uses) and str(s.get("with", {}).get("name", "")).replace(SUFFIX, "") == name: return s
    return {}


def may_ask(workflow):
    """The jobs of a workflow that are permitted to ask GitHub for an identity token."""
    top = (workflow.get("permissions") or {}).get("id-token") == "write"
    return sorted(n for n, j in workflow["jobs"].items() if (j.get("permissions") or {}).get("id-token", "write" if top and "permissions" not in j else None) == "write")


cv, lv = check["jobs"]["verdict"], lie["jobs"]["verdict"]
same("only the verdict job may ask for an identity token, in both", may_ask(check), may_ask(lie))
same("  and that is the verdict job alone", may_ask(check), ["verdict"])
same("the verdict job's permissions", cv.get("permissions"), lv.get("permissions"))
# The fingerprint, the plan and the toolchain must reach the verdict job as the challenge job's
# outputs, and not through the store of files: the check for a replaced challenge export rests on it.
FROM_OUTPUTS = {"FINGERPRINT": "${{ needs.challenge.outputs.fingerprint }}", "PLAN": "${{ needs.challenge.outputs.plan }}", "TOOLCHAIN": "${{ needs.challenge.outputs.toolchain }}"}
taken = lambda job: {k: (job.get("env") or {}).get(k) for k in FROM_OUTPUTS}
same("where the verdict job takes the fingerprint, the plan and the toolchain from", taken(cv), taken(lv))
same("  and that is the challenge job's outputs", taken(cv), FROM_OUTPUTS)
same("the outputs the challenge job gives", check["jobs"]["challenge"].get("outputs"), lie["jobs"]["challenge"].get("outputs"))
# The Lean release leaves the challenge job in a step of its own, which runs before any text of a trial is fetched
# or built: so the verdict job can install Lean, and run its controls, for a trial whose challenge could not be made.
LEAN = "Say which Lean release the goal names, before anything is built"
for label, w in (("check", check), ("lie-run", lie)):
    j = w["jobs"]["challenge"]; order = [s.get("name") for s in j["steps"]]
    same("%s: the challenge job gives the Lean release from that step" % label, (j["outputs"].get("toolchain"), step(j, LEAN).get("id")), ("${{ steps.lean.outputs.toolchain }}", "lean"))
    same("  which only reads the goal's file", step(j, LEAN).get("run"), "echo \"toolchain=$(tr -d '[:space:]' < goal/lean-toolchain)\" >> \"$GITHUB_OUTPUT\"")
    same("  after the release was checked against the allow-list and installed, and before the challenge is built",
         (LEAN in order and order.index(next(n for n in order if str(n).startswith("Install the goal's Lean release"))) < order.index(LEAN) < order.index("Build the challenge and export it")), True)
same("check: and before the bundle of a trial is fetched", [s.get("name") for s in check["jobs"]["challenge"]["steps"]].index(LEAN) < [s.get("name") for s in check["jobs"]["challenge"]["steps"]].index("Fetch the bundle of a trial"), True)
# The verdict job installs Lean when the challenge job finished, and for a trial whose challenge job did not finish
# while its answer job did: there the judge may write the answer job's rejection, and runs its controls first.
same("check: the verdict job installs Lean for a finished challenge, and for a trial whose answer job finished",
     step(cv, "Install the Lean release the challenge job used").get("if"),
     "${{ needs.challenge.result == 'success' || (inputs.answer_kind == 'cut_trial' && needs.answer.result == 'success' && needs.challenge.outputs.toolchain != '') }}")
same("  and it fetches the challenge's export only when there is one", step(cv, "Fetch the challenge's export").get("if"), "${{ needs.challenge.result == 'success' }}")
same("the step that judges the two exports", step(cv, "Run the controls, judge").get("run"), step(lv, "Run the controls, judge").get("run"))
same("the step that asks for the token", step(cv, "Ask GitHub for a token").get("run"), step(lv, "Ask GitHub for a token").get("run"))
up = lambda job, name: {k: v for k, v in step(job, uses="actions/upload-artifact@", name=name).get("with", {}).items() if k in ("path", "overwrite", "if-no-files-found")}
same("how the verdict and its token are uploaded", up(cv, "verdict"), up(lv, "verdict"))
same("  and that upload replaces what is there", up(cv, "verdict").get("overwrite"), True)
same("how the challenge's export is uploaded", up(check["jobs"]["challenge"], "challenge"), up(lie["jobs"]["challenge"], "challenge"))
same("  and that upload replaces what is there", up(check["jobs"]["challenge"], "challenge").get("overwrite"), True)
same("the step that builds and exports the challenge", step(check["jobs"]["challenge"], "Build the challenge").get("run"), step(lie["jobs"]["challenge"], "Build the challenge").get("run"))
act = lambda job, name: step(job, uses="actions/upload-artifact@", name=name).get("uses")
same("the action that uploads the verdict, by its commit", act(cv, "verdict"), act(lv, "verdict"))

# ---- what a consumer reads from GitHub's record of a check's run, by name ----
answer_steps = [s.get("name") for s in check["jobs"]["answer"]["steps"]]
after = lambda seq, name: seq[seq.index(name) + 1:][:1] if name in seq else None  # the step that follows a named one
same("check: its jobs are named challenge, answer and verdict", sorted(check["jobs"]), ["answer", "challenge", "verdict"])
same("check: the answer job has one step named `Fetch the answer`", answer_steps.count("Fetch the answer"), 1)
# A fault before the answer is fetched is the machine's, and a consumer tells by this step's name and place.
same("  and the next step is the first that touches the answer", after(answer_steps, "Fetch the answer"), ["Run the controls, build the answer in the sandbox, export it, run a control again"])

# ---- the goal-check workflow ----
goal = load("goal-check.yml")
gf, gb, gr = goal["jobs"]["fingerprints"], goal["jobs"]["build"], goal["jobs"]["report"]
started = lambda w: sorted(w.get(True) or w.get("on") or {})  # PyYAML reads the key `on` as a truth value
same("goal check: started by workflow_dispatch and nothing else, as a check is", started(goal), started(check))
same("  and that is workflow_dispatch", started(goal), ["workflow_dispatch"])
same("goal check: only the report job may ask for an identity token", may_ask(goal), ["report"])
same("goal check: the report job's permissions are the verdict job's", gr.get("permissions"), cv.get("permissions"))
same("goal check: the report job waits for fingerprints, expected inventory and every build job", (sorted(gr.get("needs") or []), gr.get("if")), (["build", "fingerprints", "inventory"], "${{ always() }}"))
same("goal check: the worker matrix is derived from a job that does not build the goal",
     (gb["needs"], gb["strategy"]["fail-fast"], sorted(goal["jobs"]["inventory"]["outputs"])),
     ("inventory", False, ["parts"]))
FROM = {"STATE": "state", "REASON": "reason_code", "MESSAGE": "message", "LEAN": "lean", "FAILED": "failed_challenges",
        "FINGERPRINTS": "fingerprints", "NEGATIONS": "negation_fingerprints", "CUTS": "cut_fingerprints",
        "EXTRA": "extra_cut_fingerprints", "EXTRA_REFUSED": "extra_cuts_refused"}
same("goal check: what the report job believes comes from the fingerprints job's outputs", {k: (gr.get("env") or {}).get(k) for k in FROM}, {k: "${{ needs.fingerprints.outputs.%s }}" % v for k, v in FROM.items()})
same("  and the fingerprints job gives each of them", sorted(gf.get("outputs") or {}), sorted(FROM.values()))
same("  and the build job gives no output at all", gb.get("outputs", {}), {})
# The plain build may be left out. Whether it was is read from the input, which the caller chose, and from how GitHub
# says the build job ended: never from anything the build job wrote.
ins = (goal.get(True) or goal.get("on"))["workflow_dispatch"]["inputs"]
same("goal check: the input `build` is a choice of two, and builds when nothing is said", (ins["build"].get("type"), ins["build"].get("options"), ins["build"].get("default"), ins["build"].get("required")), ("choice", ["all", "skip"], "all", False))
same("  and the build job is left out for the one word and for no other", gb.get("if"), "${{ inputs.build != 'skip' }}")
same("  and every job reads the word from the input", ((goal.get("env") or {}).get("BUILD"), "BUILD" in (gr.get("env") or {}), "BUILD" in (gb.get("env") or {}), "BUILD" in (gf.get("env") or {})), ("${{ inputs.build }}", False, False, False))
same("  and the report job is told how the build job ended by GitHub", (gr.get("env") or {}).get("JOBS"), "fingerprints=${{ needs.fingerprints.result }},build=${{ needs.build.result }}")
same("  and it fetches the build job's report only when that job succeeded", step(gr, "Fetch the build job's report").get("if"), "${{ needs.build.result == 'success' }}")
names = lambda job: [s.get("name") for s in job["steps"]]
TAKE = "Take every answer out of the goal"
same("goal check: the fingerprints job takes every answer out as soon as the goal is fetched", after(names(gf), "Fetch the goal at its commit"), [TAKE])
same("  by removing Proofs/ and Cuts/", step(gf, TAKE).get("run"), "rm -rf goal/Proofs goal/Cuts")
same("  and the build job, which is there to build them, does not", TAKE in names(gb), False)
runs = lambda w: sorted(str(s.get("name")) for j in w["jobs"].values() for s in j["steps"] if "${{" in str(s.get("run", "")))
same("goal check: no step puts an input or a job output into a command", runs(goal), [])
same("  nor does any step of a check", runs(check), [])
pins = lambda w: sorted({s["uses"] for j in w["jobs"].values() for s in j["steps"] if "uses" in s})
same("goal check: it uses the actions a check uses, at the same commits", pins(goal), pins(check))
swap = lambda text: (text or "").replace("verdict", "goal-check")
same("goal check: the step that asks for the token is the verdict job's, under its own names", step(gr, "Ask GitHub for a token").get("run"), swap(step(cv, "Ask GitHub for a token").get("run")))
same("  and its audience begins with a word of its own", "audience=proving-ground-goal-check:sha256:${hash}" in step(gr, "Ask GitHub for a token").get("run", ""), True)
same("goal check: the report and its token are uploaded as the verdict and its token are", up(gr, "goal-check"), {k: swap(v) if isinstance(v, str) else v for k, v in up(cv, "verdict").items()})
same("  and that upload replaces what is there", up(gr, "goal-check").get("overwrite"), True)
same("goal check: the action that uploads the report, by its commit", act(gr, "goal-check"), act(cv, "verdict"))
same("goal check: every job matches the inputs against their patterns first", [names(j)[1] for j in (gf, gb, gr)], ["Match every input against its pattern"] * 3)
# The cuts that are given reach every job as one environment variable, and the report job reads the input itself
# to know which cuts it must hear about: so it is set for the whole workflow, from the input and nothing else.
same("goal check: the cuts that are given reach every job from the input", (goal.get("env") or {}).get("EXTRA_CUTS"), "${{ inputs.extra_cuts }}")
same("  and no job sets them for itself", [k for j in (gf, gb, gr) for k in (j.get("env") or {}) if k == "EXTRA_CUTS"], [])
same("check: a cut that is given reaches every job from the three inputs", {k: (check.get("env") or {}).get(k) for k in ("CUT_PARENT", "CUT_CHILDREN", "CUT_THEOREM")},
     {"CUT_PARENT": "${{ inputs.cut_parent }}", "CUT_CHILDREN": "${{ inputs.cut_children }}", "CUT_THEOREM": "${{ inputs.cut_theorem }}"})
CUT_OPTIONS = '--cut-parent "$CUT_PARENT" --cut-children "$CUT_CHILDREN" --cut-theorem "$CUT_THEOREM"'
same("  and the challenge job and the answer job both hand them to the judge", [CUT_OPTIONS in str(step(check["jobs"][j], s).get("run")) for j, s in (("challenge", "Build the challenge"), ("answer", "Run the controls, build"))], [True, True])

# ---- a trial of a cut proposal ----
# A trial's challenge imports the statements its proposal brings. So the challenge job is given the trial's bundle, and
# for no other kind of answer is it given anything but the goal. Both jobs that build take every challenge and every
# answer out of the goal first, and all three jobs hand the judge what the run was asked for.
ONLY_TRIAL = "${{ inputs.answer_kind == 'cut_trial' }}"; TAKE_OUT = "Take every challenge and every answer out of the goal, for a trial"; BUNDLE = "Fetch the bundle of a trial"
cc, ca = check["jobs"]["challenge"], check["jobs"]["answer"]
same("trial: the kinds of answer a check takes", (check.get(True) or check.get("on"))["workflow_dispatch"]["inputs"]["answer_kind"]["options"], ["proof", "refutation", "cut", "cut_trial"])
same("trial: its new children reach every job from the input", (check.get("env") or {}).get("NEW_CHILDREN"), "${{ inputs.new_children }}")
same("  and no job sets them for itself", [k for j in (cc, ca, cv) for k in (j.get("env") or {}) if k == "NEW_CHILDREN"], [])
same("trial: the challenge job and the answer job take the challenges and the answers out as soon as the goal is fetched", [after(names(j), "Fetch the goal at its commit") for j in (cc, ca)], [[TAKE_OUT]] * 2)
same("  by removing Problems/, Proofs/ and Cuts/", [step(j, TAKE_OUT).get("run") for j in (cc, ca)], ["rm -rf goal/Problems goal/Proofs goal/Cuts"] * 2)
same("  and for a trial only", [step(j, TAKE_OUT).get("if") for j in (cc, ca)], [ONLY_TRIAL] * 2)
same("trial: the challenge job fetches the bundle just before it builds the challenge", after(names(cc), BUNDLE), ["Build the challenge and export it"])
same("  and for a trial only: for no other answer is that job given anything but the goal", step(cc, BUNDLE).get("if"), ONLY_TRIAL)
same("  and nothing else in that job reaches for the answer's address", [s_.get("name") for s_ in cc["steps"] if "ANSWER_URL" in str(s_.get("run", ""))], [BUNDLE])
same("  as the answer job fetches the answer, into a file of another name", step(cc, BUNDLE).get("run"), (step(ca, "Fetch the answer").get("run") or "").replace("answer.lean", "bundle.json"))
TRIAL_OPTION = '--new-children "$NEW_CHILDREN"'
same("trial: all three jobs hand the new children to the judge", [TRIAL_OPTION in str(step(check["jobs"][j], s).get("run")) for j, s in (("challenge", "Build the challenge"), ("answer", "Run the controls, build"), ("verdict", "Run the controls, judge"))], [True] * 3)
same("  and the challenge job hands it the bundle and the hash it must have", '--bundle "$RUNNER_TEMP/bundle.json" --answer-sha256 "$ANSWER_SHA256"' in str(step(cc, "Build the challenge").get("run")), True)
same("  and the verdict job is told what the run was asked for, and does not take it from another job", all(o in str(step(cv, "Run the controls, judge").get("run")) for o in ('--kind "$ANSWER_KIND"', '--problem "$PROBLEM"', CUT_OPTIONS)), True)
same("trial: the copy whose answer job lies names the inputs the challenge step and the verdict step read", [(lie.get("env") or {}).get(k) for k in ("NEW_CHILDREN", "CUT_PARENT", "CUT_CHILDREN", "CUT_THEOREM")], [""] * 4)


# ---- an answer in several files, and a budget longer than a level's ----
# The form an answer comes in is an input of the run. It reaches every job from the input; the answer job and the
# verdict job hand it to the judge, and the challenge job, which is given no answer, does not. A budget above a
# level's gives the two jobs that spend it a longer time limit, and an answer in several files gives the answer
# job's build more memory and the fetch of it a larger size.
given = (check.get(True) or check.get("on"))["workflow_dispatch"]["inputs"]
same("form: the input is a text that is empty unless it is given", [given.get("answer_form", {}).get(k) for k in ("type", "default", "required")], ["string", "", False])
same("form: it reaches every job from the input", (check.get("env") or {}).get("ANSWER_FORM"), "${{ inputs.answer_form }}")
same("  and no job sets it for itself", [k for j in (cc, ca, cv) for k in (j.get("env") or {}) if k == "ANSWER_FORM"], [])
FORM_OPTION = '--answer-form "$ANSWER_FORM"'
same("form: the answer job and the verdict job hand it to the judge, and the challenge job does not",
     [FORM_OPTION in str(step(check["jobs"][j], s).get("run")) for j, s in (("challenge", "Build the challenge"), ("answer", "Run the controls, build"), ("verdict", "Run the controls, judge"))], [False, True, True])
same("form: the copy whose answer job lies names the input the verdict step reads, and leaves it empty", (lie.get("env") or {}).get("ANSWER_FORM"), "")
LONG = "${{ fromJSON(inputs.budget_seconds) > 1500 && 350 || 60 }}"
same("budget: the answer job and the verdict job have 350 minutes for a budget above a level's, and 60 otherwise", [j.get("timeout-minutes") for j in (ca, cv)], [LONG] * 2)
same("  and the challenge job, which builds no answer, has 60", cc.get("timeout-minutes"), 60)
MEMORY = lambda j: [(s_.get("env") or {}).get("PG_MEMORY_MAX") for s_ in j["steps"] if "PG_MEMORY_MAX" in (s_.get("env") or {})]
same("form: the answer job's build may hold 13G for an answer in several files, and 10G for any other", MEMORY(ca), ["${{ inputs.answer_form == 'modules' && '13G' || '10G' }}"])
same("  and that is set where the control group is made", "PG_MEMORY_MAX" in (step(ca, "Install the goal's Lean release").get("env") or {}), True)
same("  and no other job sets a limit of its own", [MEMORY(j) for j in (cc, cv)], [[], []])
FETCH = step(ca, "Fetch the answer").get("run") or ""
same("form: an answer in several files may be 8 MiB as it is fetched, and any other answer 256 KiB",
     [text in FETCH for text in ("limit=262144; seconds=60", 'if [ "$ANSWER_FORM" = modules ]; then limit=8388608; seconds=300; fi', '--max-filesize "$limit" --max-time "$seconds"')], [True] * 3)
# The judge's own numbers are the ones the workflow and the check of the inputs use.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import judge  # noqa: E402
INPUTS_SH = open(os.path.join(ROOT, "judge", "inputs.sh"), encoding="utf-8").read()
same("budget: the most the judge knows is 18000 seconds", judge.MAX_BUDGET, 18000)
same("  and the time limit grows above the budget a level can have", (judge.LEVEL_BUDGET, "> %d &&" % judge.LEVEL_BUDGET in LONG), (1500, True))
same("form: the size the workflow fetches is the size the judge takes, for a bundle and for a file", (judge.MAX_BUNDLE, judge.MAX_ANSWER), (8388608, 262144))
same("form: the check of the inputs knows the forms the judge knows, and no other", '[[ "${ANSWER_FORM:-}" =~ ^(%s)?$ ]] ||' % "|".join(f for f in judge.FORMS if f) in INPUTS_SH, True)
same("budget: the check of the inputs takes a budget up to the most the judge knows, and no longer one", '[ "$BUDGET" -le %d ] ||' % judge.MAX_BUDGET in INPUTS_SH, True)
# 350 minutes must hold the build and the export inside the longest budget, with what comes before them.
same("budget: the longest budget fits the time limit, with 50 minutes to spare for the steps around the build", 350 * 60 - judge.MAX_BUDGET >= 3000, True)


# ---- goal-lie-run.yml still copies goal-check.yml where the goal-lies test rests on it ----
glie = load("goal-lie-run.yml"); lf, ll, lr = glie["jobs"]["fingerprints"], glie["jobs"]["liar"], glie["jobs"]["report"]
same("goal lies: only the report job may ask for an identity token, in the copy too", may_ask(glie), may_ask(goal))
same("goal lies: the report job's permissions", lr.get("permissions"), gr.get("permissions"))
same("goal lies: what the report job believes comes from the fingerprints job's outputs", {k: (lr.get("env") or {}).get(k) for k in FROM}, {k: (gr.get("env") or {}).get(k) for k in FROM})
same("goal lies: the outputs the fingerprints job gives", lf.get("outputs"), gf.get("outputs"))
same("goal lies: the liar stands where the build job stands, with no output and no token", (ll.get("outputs", {}), ll.get("permissions")), (gb.get("outputs", {}), gb.get("permissions")))
same("goal lies: the report job waits for both jobs, and runs however they ended", (sorted(lr.get("needs") or []), lr.get("if")), (["fingerprints", "liar"], gr.get("if")))
# Each step of the two trusted jobs runs what the original's step of that name runs.
for job, original, label in ((lf, gf, "fingerprints"), (lr, gr, "report")):
    for name_ in names(original):
        if name_ is None: continue
        same("goal lies: the %s job's step `%s`" % (label, name_[:44]), step(job, name_).get("run"), step(original, name_).get("run")) if "run" in step(original, name_) else None
same("goal lies: the fingerprints job has the original's steps, in order", names(lf), names(gf))
same("goal lies: the report job has the original's steps, in order", names(lr), names(gr))
GSUFFIX = "-${{ inputs.lie }}"
gup = lambda job, name: {k: v for k, v in next((s_.get("with", {}) for s_ in job["steps"] if str(s_.get("uses", "")).startswith("actions/upload-artifact@") and str(s_.get("with", {}).get("name", "")).replace(GSUFFIX, "") == name), {}).items() if k in ("path", "overwrite", "if-no-files-found")}
same("goal lies: how the report and its token are uploaded", gup(lr, "goal-check"), up(gr, "goal-check"))
same("goal lies: no step puts an input or a job output into a command", runs(glie), [])
same("goal lies: it uses the actions a goal check uses, at the same commits", pins(glie), pins(goal))

print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
