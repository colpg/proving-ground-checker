#!/usr/bin/env python3
"""goal_check.py precheck --goal DIR
goal_check.py fingerprints --goal DIR [--total-seconds N]      (reads EXTRA_CUTS and ONLY from the environment)
goal_check.py build --goal DIR --out DIR [--budget SECONDS] [--total-seconds N]
goal_check.py report [--build FILE] [--jobs fingerprints=RESULT,build=RESULT]

A goal check: what Proving Ground asks about a whole goal at one commit. It judges nothing. The
goal-check workflow runs it as three jobs on three machines.

    precheck      reads the goal and builds nothing. It says whether the goal's Lean release and
                  its dependencies are on the allow-lists, and whether its manifests can be read.
                  A goal it refuses has failed its check. Once it has passed, a step that cannot
                  set the machine up is the machine's doing and not the goal's.
    fingerprints  is given the goal with every answer taken out. It makes the challenge of each
                  problem, of each settle problem's negation and of each cut, exactly as the
                  challenge job of a check does, and gives the SHA-256 of each export.
    build         is given the goal as it is, and builds every file in Proofs/ and Cuts/ inside
                  the sandbox, one at a time. It is the only step that runs answers, and all it
                  says is which files did not build.
    report        runs nothing of the goal's. It reads the fingerprints step's findings from the
                  environment, where the workflow puts that job's outputs, and the build step's
                  report from a file, and writes goal-check.json to standard output.

A goal check ends in one of three ways:

    passed   every challenge was built and exported, and the plain build ran to its end. The
             report gives the fingerprints, and the answer files that did not build
    failed   the goal cannot be checked as it is at this commit: a release or a dependency that
             is not on the allow-lists, a manifest that cannot be read, or a challenge that does
             not build. The report gives no fingerprints
    fault    a control misbehaved, or a job did not finish. It says nothing about the goal

Whether a challenge that does not build is the goal's doing is decided as it is for an answer: a
pair of the checker's own files that must be accepted is judged before the first challenge and
again after the last.

A goal check can be given cuts that are in no manifest of the goal: cuts that were proposed from
outside the goal's repository. They arrive as the input `extra_cuts`, a JSON list of
{"id", "parent", "children", "theorem"}, and the fingerprints step makes the challenge of each
after the goal's own, exactly as a check of such a cut does. None of them is the goal's doing, so
none of them can fail the goal: one that cannot be read at this commit, or whose challenge does
not build, or that was not reached inside the time, is named in the report with its reason, and
the others get their fingerprints. A given cut whose fingerprint has changed has gone stale as a
cut of the goal's own does, when a statement under it changes.

A goal check can be asked to keep to some of the goal's problems: the input `only`, a JSON list of
problem identifiers. The goal is still read whole, and a manifest that cannot be read fails it as
before. But the fingerprints step then makes only the challenges of the problems that were named,
of the negations of those among them that are to settle, and of the goal's cuts that name one of
them as parent or as child. The report says `only`, with the list as it was given, and holds the
fingerprints of those challenges and of no other: so a report of part of a goal cannot be read as
a report of the whole. A name that is no problem of the goal at this commit fails the check, and
no fingerprint is given. `only` goes only with a plain build that is left out, since the plain
build is of the whole goal; a nightly check always builds, so it can keep to no problems.

The build step's word is believed for nothing but this: a file it names, if it is an answer file
of this goal, is listed as not building. A file it did not reach inside its time is listed too,
since nothing showed that it builds. All a lie there can cause is that answers are judged again.

The build step does not build a large answer: an answer that came in several files, or an answer to
a problem whose manifest asks for a budget longer than any other check has. Such an answer was given
hours to build when it was judged, and the build step gives a file 25 minutes at most. Built here it would
be listed as not building at every goal check, and be judged again each time for nothing. It is
carried over by its verdict: the report names it under `carried_over`, in neither of the other two
lists, and says nothing more of it. Its problem's fingerprint is made like every other, so a
statement that changes under it still shows.

`fingerprints` and `build` run `lake` and `bwrap` and write inside the goal directory; they are
meant for a machine that is thrown away afterwards. `precheck` and `report` change nothing."""
import argparse, json, os, re, shutil, sys, tempfile, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import deps_check, judge  # noqa: E402
import build_shards  # noqa: E402

ROOT = os.path.dirname(judge.HERE)
KIND = "proving-ground.goal-check.v1"
BUILD_KIND = "proving-ground.goal-build.v1"
ANSWER_FILE = re.compile(r"(?:Proofs|Cuts)/[a-z][a-z0-9_]{0,66}\.lean")
SHA256 = re.compile(r"[0-9a-f]{64}")
REASON = re.compile(r"[a-z][a-z0-9_]{0,63}")
# A job output reaches the report job as an environment variable, and Linux gives one variable at
# most 128 KiB. A goal whose fingerprints do not fit is refused, and never reported in part.
MAX_OUTPUT = 100_000
MAX_LISTED = 2000           # answer files one report names as not building
MAX_FAILED = 20             # challenges one report names as not building
MAPS = ("fingerprints", "negation_fingerprints", "cut_fingerprints")
MAX_EXTRA = 200             # cuts one goal check may be given beside the goal's own
MAX_EXTRA_TEXT = 60_000     # characters of the input that gives them: GitHub allows a run's inputs 65,535 in all
EXTRA_REASONS = ("unreadable", "challenge_does_not_build", "not_reached")   # why a given cut has no fingerprint
NO_EXTRA = {"extra_cut_fingerprints": {}, "extra_cuts_refused": []}
MAX_ONLY = 500              # problems one goal check may be asked to keep to
MAX_ONLY_TEXT = 20_000      # characters of the input that names them
compact = lambda x: json.dumps(x, separators=(",", ":"), sort_keys=True)


def ids(goal, sub):
    d = os.path.join(goal, "proving-ground", sub)
    return sorted(f[:-5] for f in os.listdir(d) if f.endswith(".toml")) if os.path.isdir(d) else []


def read_extra_cuts(text):
    """The cuts a goal check was given beside the goal's own, from the text of the input `extra_cuts`. Returns a
    list of {"id", "parent", "children", "theorem"}, empty for an empty text. Raises AssertionError for a text
    that is not such a list. It reads no goal."""
    if not text: return []
    assert len(text) <= MAX_EXTRA_TEXT, "extra_cuts is longer than %d characters" % MAX_EXTRA_TEXT
    try: cuts = json.loads(text)
    except (ValueError, RecursionError): raise AssertionError("extra_cuts is not JSON") from None
    assert isinstance(cuts, list) and len(cuts) <= MAX_EXTRA, "extra_cuts is not a list of at most %d cuts" % MAX_EXTRA
    out = []
    for c in cuts:
        assert isinstance(c, dict) and sorted(c) == ["children", "id", "parent", "theorem"], "a cut in extra_cuts does not have exactly an id, a parent, children and a theorem"
        assert isinstance(c["id"], str) and judge.ID.fullmatch(c["id"]), "a cut's id in extra_cuts is not an identifier"
        assert isinstance(c["children"], list), "a cut's children in extra_cuts are not a list"
        given = judge.given_cut(c["parent"], c["children"], c["theorem"])
        assert given is not None, "a cut in extra_cuts names nothing"
        out.append(dict(given, id=c["id"]))
    assert len({c["id"] for c in out}) == len(out), "an id is given twice in extra_cuts"
    return out


def read_only(text):
    """The problems a goal check was asked to keep to, from the text of the input `only`. Returns the list of
    identifiers in the order given, or None for an empty text: then the check is of the whole goal. Raises
    AssertionError for a text that is not such a list; a list that names nothing is not one. It reads no goal."""
    if not text: return None
    assert len(text) <= MAX_ONLY_TEXT, "only is longer than %d characters" % MAX_ONLY_TEXT
    try: ids = json.loads(text)
    except (ValueError, RecursionError): raise AssertionError("only is not JSON") from None
    assert isinstance(ids, list) and 1 <= len(ids) <= MAX_ONLY, "only is not a list of 1 to %d problems" % MAX_ONLY
    assert all(isinstance(i, str) and judge.ID.fullmatch(i) for i in ids), "a name in only is not an identifier"
    assert len(set(ids)) == len(ids), "a problem is named twice in only"
    return ids


def precheck(goal):
    """Reads the goal and builds nothing. Returns (None, found) for a goal a check can go on with,
    or ((reason code, message), found). `found` names the problems, the settle problems among
    them, and the cuts."""
    found = {"problems": [], "settle": [], "cuts": []}
    no = lambda code, message: ((code, str(message)[:300]), found)
    # The Lean release, read as setup.sh reads it.
    try: spec = "".join(open(os.path.join(goal, "lean-toolchain"), encoding="utf-8").read().split())
    except (OSError, UnicodeDecodeError): return no("lean_release", "the goal has no lean-toolchain file that can be read")
    version = spec.split(":")[-1]; version = version[1:] if version.startswith("v") else version
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version): return no("lean_release", "not a Lean release: %s" % spec[:60])
    releases = json.load(open(os.path.join(ROOT, "lean-releases.json"), encoding="utf-8"))
    if not releases.get(version, {}).get("linux_x86_64_sha256"): return no("lean_release_not_allowed", "Lean %s is not on the allow-list (lean-releases.json)" % version)
    # The dependencies, as deps.sh checks them before any `lake` command.
    if not os.path.isfile(os.path.join(goal, "lake-manifest.json")): return no("dependencies_refused", "the goal has no lake-manifest.json")
    bad = deps_check.check(goal, os.path.join(ROOT, "allowed-dependencies.json"))
    if bad: return no("dependencies_refused", bad[0])
    # The manifests: every challenge must be writable from them.
    try:
        for i in ids(goal, "problems"):
            # Problems/ holds a problem's challenge under its id, a cut's under cut_<cut>, a negation's
            # under <id>_neg, and the goal's own check_axioms.lean. An id of one of those forms could
            # take another file's place.
            assert not i.startswith(("cut_", "check_")) and not i.endswith("_neg"), "a problem's id may not start with cut_ or check_, or end in _neg: %r" % i
            m = judge.manifest(goal, "problems", i); judge.plan(goal, i, "proof"); found["problems"].append(i)
            if m.get("kind") == "settle": judge.plan(goal, i, "refutation"); found["settle"].append(i)
        for c in ids(goal, "cuts"): judge.plan(goal, c, "cut"); found["cuts"].append(c)
    except Exception as e:  # noqa: BLE001 - whatever a manifest can do to its reader, it is the goal's doing
        return no("manifest_unreadable", "%s: %s" % (type(e).__name__, e))
    if not found["problems"]: return no("no_problems", "the goal has no problem")
    return None, found


def is_large(goal, rel):
    """Whether an answer file is a large answer's: a proof or a refutation that has modules of its own, in the
    directory of its name, or that answers a problem whose manifest asks for a longer budget. It reads file names
    and one manifest, and runs nothing. A manifest that cannot be read asks for nothing here: the precheck is
    what refuses a goal for it."""
    if not rel.startswith("Proofs/"): return False
    stem = rel[len("Proofs/"):-len(".lean")]
    if os.path.isdir(os.path.join(goal, "Proofs", stem)): return True
    try: return judge.asks(judge.manifest(goal, "problems", stem[:-4] if stem.endswith("_neg") else stem))["budget_seconds"] is not None
    except Exception: return False  # noqa: BLE001 - whatever a manifest can do to its reader


def all_answers_in(goal):
    """The goal's answer files, as Proofs/<name>.lean and Cuts/<name>.lean."""
    files = []
    for d in ("Proofs", "Cuts"):
        for f in sorted(os.listdir(os.path.join(goal, d))) if os.path.isdir(os.path.join(goal, d)) else []:
            rel = "%s/%s" % (d, f)
            if ANSWER_FILE.fullmatch(rel) and os.path.isfile(os.path.join(goal, rel)): files.append(rel)
    return files


def answers_in(goal):
    """The answer files the build step builds: all of them but the large answers'. The job that plans the build's
    workers and each worker read the same list from here."""
    return [rel for rel in all_answers_in(goal) if not is_large(goal, rel)]


def carried_in(goal):
    """The answer files the build step does not build, because they are large answers'."""
    return [rel for rel in all_answers_in(goal) if is_large(goal, rel)]


def fingerprints(goal, total, extra=(), only=None):
    """The fingerprints step. Returns its findings: a state (passed, failed or fault) with a reason,
    and the fingerprints of the problems, of the settle problems' negations and of the cuts. `extra`
    is the cuts that were given beside the goal's own, as read_extra_cuts() returns them: each gets a
    fingerprint or a reason why it has none, and none of them changes the state. `only` is the
    problems the check was asked to keep to, as read_only() returns them, or None for the whole
    goal: with it, only the challenges of those problems, of their negations and of the goal's cuts
    that name one of them are made."""
    F = dict({m: {} for m in MAPS}, state="fault", reason_code="", message="", failed_challenges=[], lean=judge.lean_version(), extra_cut_fingerprints={}, extra_cuts_refused=[])
    # Fingerprints leave this step only with `passed`: never some of a goal's, and never beside a fault.
    end = lambda state, code, message: dict(F, state=state, reason_code=code, message=str(message)[:300], **({} if state == "passed" else dict({m: {} for m in MAPS}, **NO_EXTRA)))
    if any(os.path.exists(os.path.join(goal, d)) for d in ("Proofs", "Cuts")):
        return end("fault", "answers_present", "the goal still holds Proofs/ or Cuts/, and this step is given no answer")
    refused, found = precheck(goal)
    if refused: return end("failed", *refused)
    ok, before = judge.controls(); F["controls"] = before
    if not ok: return end("fault", "controls", "the judge is not working on this machine")
    todo = [(i, "proof", MAPS[0]) for i in found["problems"]] + [(i, "refutation", MAPS[1]) for i in found["settle"]] + [(c, "cut", MAPS[2]) for c in found["cuts"]]
    whole = len(todo)
    if only is not None:
        # Before anything is built. The precheck has read every manifest, so a cut's can be read again here.
        unknown = [i for i in only if i not in found["problems"]]
        if unknown: return end("failed", "only_names_no_problem", "%d of the %d names in only are no problem of the goal at this commit; the first is %s" % (len(unknown), len(only), unknown[0]))
        named = set(only); names = lambda c: {c["parent"]} | set(c["children"])
        todo = [t for t in todo if (t[0] in named if t[1] != "cut" else bool(names(judge.manifest(goal, "cuts", t[0])) & named))]
    t0 = time.time(); work = tempfile.mkdtemp(prefix="pg-goal-check-"); late = 0
    for ident, kind, where in todo:
        left = total - (time.time() - t0)
        if left < 1: late += 1; continue
        # Only what making the challenge raises is the goal's doing. Nothing else belongs inside this `try`.
        try: p = judge.make_challenge(goal, ident, kind, work, seconds=max(1, min(1500, int(left))))
        except judge.GOAL_ERRORS as e:
            F["failed_challenges"].append({"id": ident, "kind": kind, "message": str(e)[:300]})
            print("challenge %-40s %-10s DOES NOT BUILD: %s" % (ident, kind, str(e)[:200]), flush=True); continue
        F[where][ident] = p["fingerprint"]
        print("challenge %-40s %-10s %s  %6.1fs  export %d bytes" % (ident, kind, p["fingerprint"][:16], p["seconds"], p["export_bytes"]), flush=True)
    # The cuts that were given, in what is left of the time and before the last control. A goal's own challenge
    # that fails has failed the goal. A given cut that fails is named with its reason, and the goal has still passed.
    def refuse(c, code, message):
        F["extra_cuts_refused"].append({"id": c["id"], "reason_code": code, "message": str(message)[:200]})
        print("given cut %-40s %s: %s" % (c["id"], code.upper(), str(message)[:200]), flush=True)
    for c in extra:
        left = total - (time.time() - t0)
        if left < 1: refuse(c, "not_reached", "not reached inside %d seconds" % total); continue
        # Whether the cut can be stated at this commit, and then whether its challenge builds: two reasons.
        try: judge.plan(goal, c["id"], "cut", c)
        except judge.GOAL_ERRORS as e: refuse(c, "unreadable", "%s: %s" % (type(e).__name__, e)); continue
        try: p = judge.make_challenge(goal, c["id"], "cut", work, seconds=max(1, min(1500, int(left))), cut=c)
        except judge.GOAL_ERRORS as e: refuse(c, "challenge_does_not_build", e); continue
        F["extra_cut_fingerprints"][c["id"]] = p["fingerprint"]
        print("given cut %-40s %s  %6.1fs  export %d bytes" % (c["id"], p["fingerprint"][:16], p["seconds"], p["export_bytes"]), flush=True)
    shutil.rmtree(work, ignore_errors=True); spent = time.time() - t0
    ok, after = judge.controls(after=True); F["controls_after"] = after
    if not ok: return end("fault", "controls_after", "the judge stopped working on this machine while the challenges were made")
    bad = F["failed_challenges"]; F["failed_challenges"] = bad[:MAX_FAILED]
    if bad: return end("failed", "challenge_does_not_build", "%d of %d challenges do not build; the first is %s (%s): %s" % (len(bad), len(todo), bad[0]["id"], bad[0]["kind"], bad[0]["message"]))
    if late: return end("failed", "challenges_out_of_time", "%d of %d challenges were not reached inside %d seconds" % (late, len(todo), total))
    if any(len(compact(F[m])) > MAX_OUTPUT for m in MAPS): return end("failed", "too_many_problems", "the goal's fingerprints do not fit in one goal check")
    # With at most MAX_EXTRA cuts and messages of 200 characters, what is said of the given cuts fits a job output.
    assert all(len(compact(F[m])) <= MAX_OUTPUT for m in NO_EXTRA), "what is said of the given cuts does not fit a job output"
    given = "; of %d cuts that were given, %d have a fingerprint" % (len(extra), len(F["extra_cut_fingerprints"])) if extra else ""
    part = "" if only is None else ", of the %d the goal has: those of the problems that were named, %d in number, and of the cuts that name one" % (whole, len(only))
    return end("passed", "passed", "%d challenges built and exported in %.0f seconds%s%s" % (len(todo), spent, part, given))


def plain_build(goal, budget, total, shard=None):
    """The build step. Returns its report. Its state is `done` when every answer file was either
    built or listed; anything else means the report says nothing."""
    B = {"kind": BUILD_KIND, "state": "fault", "sandbox_route": os.environ.get("PG_SANDBOX_ROUTE"), "files": 0, "not_building": [], "not_reached": []}
    refused, _ = precheck(goal)
    if refused: return dict(B, state="refused", reason_code=refused[0], message=refused[1])
    ok, before = judge.controls(); B["controls"] = before
    if not ok: return dict(B, reason_code="controls", message="the judge is not working on this machine")
    # Every worker names the large answers, which none of them builds: they are in no worker's share.
    files = answers_in(goal); carried = carried_in(goal)
    if carried: B["carried_over"] = carried
    if shard is not None:
        planned = build_shards.plan(files)
        if not 0 <= shard < len(planned):
            return dict(B, reason_code="build_inventory", message="worker is outside this commit's inventory")
        B["shard"] = planned[shard]
        files = files[shard::len(planned)]
    B["files"] = len(files); t0 = time.time(); killed = judge.oom_kills()
    disk = lambda: "the disk" if shutil.disk_usage(goal).free < judge.DISK_MARGIN else None
    for rel in files:
        left = total - (time.time() - t0)
        if left < 1: B["not_reached"].append(rel); continue
        allowed = max(1, min(budget, int(left)))
        rc, o, e, secs = judge.in_sandbox(["lake", "build", rel[:-5].replace("/", ".")], goal, allowed, watch=disk)
        now = judge.oom_kills(); built = rc == 0 and now == killed
        # The clock stopped it (an exit code of None), nothing else did, and the clock was what was left of the run and
        # not the file's own budget: nothing is known of the file. One that runs past its own budget did not build.
        cut_off = rc is None and now == killed and allowed < budget
        killed = now
        if cut_off: B["not_reached"].append(rel)
        elif not built: B["not_building"].append(rel)
        print("%-5s %-60s %6.1fs  %s" % ("built" if built else "CUT" if cut_off else "NOT", rel, secs, "" if built else judge.first_error(o + e, "exit %s" % rc)[:120]), flush=True)
    B["seconds"] = round(time.time() - t0, 1)
    ok, after = judge.controls(after=True); B["controls_after"] = after
    if not ok: return dict(B, reason_code="controls_after", message="the judge stopped working on this machine while the answers were built")
    return dict(B, state="done")


def read_map(text):
    """A job output that must be a map of identifiers to hashes. Returns the map, or None."""
    try: m = json.loads(text or "")
    except ValueError: return None
    good = isinstance(m, dict) and all(isinstance(k, str) and judge.ID.fullmatch(k) and isinstance(v, str) and SHA256.fullmatch(v) for k, v in m.items())
    return m if good else None


def read_refused(text):
    """A job output that must be a list of given cuts with the reason each has no fingerprint. Returns the list, or None."""
    try: l = json.loads(text or "")
    except ValueError: return None
    good = isinstance(l, list) and all(isinstance(r, dict) and sorted(r) == ["id", "message", "reason_code"] and isinstance(r["id"], str) and judge.ID.fullmatch(r["id"])
                                       and r["reason_code"] in EXTRA_REASONS and isinstance(r["message"], str) and len(r["message"]) <= 200 for r in l)
    return l if good else None


def unquote(text, default=None):
    """A job output that was written as JSON. Returns the value, or `default`."""
    try: return json.loads(text or "")
    except ValueError: return default


def report(env, jobs, build):
    """goal-check.json. `env` holds the workflow's inputs and the fingerprints job's outputs, `jobs`
    how the two jobs ended, and `build` the build job's report, which may be anything at all."""
    R = {"kind": KIND, "check": env.get("CHECK"), "check_kind": env.get("CHECK_KIND"),
         "goal": {"repository": env.get("PG_GOAL_REPOSITORY"), "commit": env.get("PG_GOAL_COMMIT")},
         "checker": {x: env.get(e) for x, e in (("repository", "GITHUB_REPOSITORY"), ("sha", "GITHUB_SHA"), ("run_id", "GITHUB_RUN_ID"), ("run_attempt", "GITHUB_RUN_ATTEMPT"), ("workflow_ref", "GITHUB_WORKFLOW_REF"), ("event", "GITHUB_EVENT_NAME"), ("actor", "GITHUB_ACTOR"), ("triggering_actor", "GITHUB_TRIGGERING_ACTOR"))},
         "jobs": jobs, "judge": {"lean": unquote(env.get("LEAN"))},
         "fingerprints": {}, "negation_fingerprints": {}, "cut_fingerprints": {}, "not_building": [], "not_reached": [],
         # The cuts that were given beside the goal's own: a fingerprint for each, or the reason it has none.
         "extra_cuts": {"fingerprints": {}, "refused": []}}
    # The problems the check was asked to keep to. What was asked is read from the input itself, which every job
    # matched against its pattern before it went on. A report of part of a goal says so whatever its finding is;
    # a report of the whole goal has no such field.
    try: only = read_only(env.get("ONLY") or "")
    except AssertionError: only = False
    if only: R["only"] = only

    def end(outcome, code, message, fault_kind=None):
        R.update(outcome=outcome, reason_code=code if isinstance(code, str) and REASON.fullmatch(code) else "unreadable", message=str(message or "")[:300])
        # A fault is the machine's when it rests on the job that ran no answer, and `answer_side`
        # when it rests on the job that built them. A finding that is not a fault names no kind.
        if outcome == "fault": R["fault_kind"] = fault_kind or "machine"
        return R

    state, said = env.get("STATE"), unquote(env.get("MESSAGE"), "")
    if jobs.get("fingerprints") != "success" or state not in ("passed", "failed", "fault"):
        return end("fault", "fingerprints_job", "the job that makes the challenges did not finish")
    if state == "fault": return end("fault", env.get("REASON"), said)
    if state == "failed":
        failed = unquote(env.get("FAILED"), [])
        if isinstance(failed, list): R["failed_challenges"] = failed[:MAX_FAILED]
        return end("failed", env.get("REASON"), said)
    fp, neg, cuts = (read_map(env.get(n)) for n in ("FINGERPRINTS", "NEGATIONS", "CUTS"))
    if not fp or neg is None or cuts is None: return end("fault", "fingerprints_output", "the fingerprints did not arrive as their job gave them")
    if only is False: return end("fault", "fingerprints_output", "the input that names the problems to keep to cannot be read")
    if only:
        # Exactly the problems that were named have a fingerprint, and no negation of another problem has one.
        if sorted(fp) != sorted(only) or not set(neg) <= set(only):
            return end("fault", "fingerprints_output", "the fingerprints that arrived are not those of the problems that were named")
        # The plain build is of the whole goal. goal_inputs.sh lets `only` through only where it is left out.
        if env.get("BUILD") != "skip": return end("fault", "fingerprints_output", "problems were named, and the plain build was not left out")
    # The cuts that were given: every one of them, and nothing else, has a fingerprint or a reason. What was
    # given is read from the input itself, which every job matched against its pattern before it went on.
    try: asked = [c["id"] for c in read_extra_cuts(env.get("EXTRA_CUTS") or "")]
    except AssertionError: asked = None
    extra, refused = read_map(env.get("EXTRA") or "{}"), read_refused(env.get("EXTRA_REFUSED") or "[]")
    if asked is None or extra is None or refused is None or sorted(list(extra) + [r["id"] for r in refused]) != sorted(asked):
        return end("fault", "fingerprints_output", "what was found of the cuts that were given did not arrive as its job gave it")
    if env.get("BUILD") == "skip":
        # The caller asked for the plain build to be left out (the input `build`, which every job matched against its
        # pattern). Then the build job must have ended as skipped. The report says that no answer was built, in a
        # field of its own, so that an empty list is not read as "every answer builds". Nothing the build job could
        # have written is read here.
        if jobs.get("build") != "skipped":
            return end("fault", "build_job", "the plain build was to be left out, and its job did not end as skipped")
        R.update(fingerprints=fp, negation_fingerprints=neg, cut_fingerprints=cuts, extra_cuts={"fingerprints": extra, "refused": refused}, not_building=[], not_reached=[], plain_build={"skipped": True})
        return end("passed", "passed", said)
    lists = [build.get(k) for k in ("not_building", "not_reached")] if isinstance(build, dict) else []
    if jobs.get("build") != "success" or not lists or build.get("kind") != BUILD_KIND or build.get("state") != "done" or not all(isinstance(l, list) for l in lists):
        return end("fault", "build_job", "the plain build of the goal's answers did not finish", "answer_side")
    # Only a file that could be an answer of this goal is listed, whatever the build job said.
    known = {"Proofs/%s.lean" % i for i in fp} | {"Proofs/%s_neg.lean" % i for i in neg} | {"Cuts/%s.lean" % c for c in list(cuts) + asked}
    pick = lambda l: sorted({f for f in l if isinstance(f, str) and f in known})
    # Two lists, never one: a file that did not build is a finding about the file, and one that was not reached is
    # a finding about the run. A file named in both did not build.
    broken = pick(lists[0]); late = [f for f in pick(lists[1]) if f not in broken]
    # A third list: the large answers, which the build step does not build. Only a proof or a refutation can be
    # one, and a file the build step also named in one of the other two lists stays there.
    said_carried = build.get("carried_over"); proofs = {f for f in known if f.startswith("Proofs/")}
    carried = sorted({f for f in (said_carried if isinstance(said_carried, list) else []) if isinstance(f, str) and f in proofs and f not in broken and f not in late})
    R.update(fingerprints=fp, negation_fingerprints=neg, cut_fingerprints=cuts, extra_cuts={"fingerprints": extra, "refused": refused},
             not_building=broken[:MAX_LISTED], not_reached=late[:MAX_LISTED], plain_build={"did_not_build": len(broken), "not_reached": len(late)})
    # Said only where there is one: the report of a goal with no large answer is as it always was.
    if carried: R["carried_over"] = carried[:MAX_LISTED]; R["plain_build"]["carried_over"] = len(carried)
    # Reaching every file is different from every file building, and from judging a theorem.
    if type(build.get("workers")) is int and 1 <= build["workers"] <= 4 and type(build.get("files")) is int:
        R["plain_build"].update(workers=build["workers"], files=build["files"],
                                coverage="incomplete" if build["not_reached"] else "complete",
                                unreached_files=late[:MAX_LISTED])
    return end("passed", "passed", said)


def read_build(path, environ):
    """What the build job, or its workers, handed over: a report, or None when nothing readable did."""
    try:
        if "BUILD_PLAN" in environ:
            # An empty plan in a partitioned workflow must never fall back to a single artifact.
            from pathlib import Path
            return build_shards.collect(Path(path).parent, json.loads(environ["BUILD_PLAN"]), BUILD_KIND)
        if path:
            with open(path, encoding="utf-8") as src:
                return json.load(src)
    except (OSError, ValueError, TypeError, KeyError, RecursionError): pass
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("precheck", allow_abbrev=False); p.add_argument("--goal", required=True)
    f = sub.add_parser("fingerprints", allow_abbrev=False); f.add_argument("--goal", required=True); f.add_argument("--total-seconds", type=int, default=5400)
    b = sub.add_parser("build", allow_abbrev=False)
    for n in ("--goal", "--out"): b.add_argument(n, required=True)
    b.add_argument("--budget", type=int, default=1500); b.add_argument("--total-seconds", type=int, default=6000)
    b.add_argument("--shard", type=int, choices=range(4))
    r = sub.add_parser("report", allow_abbrev=False); r.add_argument("--build", default=""); r.add_argument("--jobs", default="")
    A = ap.parse_args()

    def outputs(pairs):
        # One line each. Every value that a goal's text can reach is written as JSON, so that no
        # line break in it can start an output of its own.
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
                for name, value in pairs: out.write("%s=%s\n" % (name, value))

    if A.cmd == "precheck":
        refused, found = precheck(os.path.abspath(A.goal))
        state, code, message = ("failed",) + refused if refused else ("ok", "", "%d problems, %d of them to settle, and %d cuts" % (len(found["problems"]), len(found["settle"]), len(found["cuts"])))
        outputs([("state", state), ("reason_code", code), ("message", json.dumps(message))])
        print(state, code, "|", message); return

    if A.cmd == "fingerprints":
        # Trusted with the fingerprints: it is given the goal and no answer.
        # The cuts that were given arrive in the environment, as every input does. goal_inputs.sh has read them once.
        # So do the problems the check was asked to keep to.
        F = fingerprints(os.path.abspath(A.goal), A.total_seconds, read_extra_cuts(os.environ.get("EXTRA_CUTS", "")), read_only(os.environ.get("ONLY", "")))
        outputs([("state", F["state"]), ("reason_code", F["reason_code"]), ("message", json.dumps(F["message"])), ("lean", json.dumps(F["lean"])),
                 ("failed_challenges", compact(F["failed_challenges"]))] + [(m, compact(F[m])) for m in MAPS + tuple(NO_EXTRA)])
        print(F["state"], F["reason_code"], "|", F["message"]); return

    if A.cmd == "build":
        # Not trusted: it builds agents' answers.
        B = plain_build(os.path.abspath(A.goal), A.budget, A.total_seconds, A.shard); os.makedirs(A.out, exist_ok=True)
        json.dump(B, open(os.path.join(A.out, "build.json"), "w", encoding="utf-8"), indent=1)
        print(B["state"], B.get("reason_code", ""), "|", "%d files, %d did not build, %d not reached" % (B["files"], len(B["not_building"]), len(B["not_reached"]))); return

    # report: trusted with the finding. It runs nothing of the goal's.
    build = read_build(A.build, os.environ)
    jobs = dict(x.split("=", 1) for x in A.jobs.split(",") if "=" in x)
    print(json.dumps(report(os.environ, jobs, build), indent=1))


if __name__ == "__main__":
    main()
