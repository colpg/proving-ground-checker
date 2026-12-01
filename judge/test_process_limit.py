"""Checks, without Lean, how the answer step reads a build that the limit on processes stopped.

A check runs an answer's build in a control group that allows 4096 processes and threads at one time. A build
that meets the limit does not say so: Lean exits with a code, or aborts, or the build ends with no message at
all. Read as `build_failed`, that tells a prover that a sound file does not build. The kernel counts each process
it turned away, on the line `max` of the group's pids.events, and the answer step reads that count before and
after: a step that failed while the count rose is `resource_limit`.

The build and the export are replaced here by stand-ins, and the control group by a directory with the two
files the judge reads. The self-test's `process-limit` job runs the real build under a limit of twelve.
Run it with: python3 judge/test_process_limit.py"""
import os, shutil, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import judge  # noqa: E402

tmp = tempfile.mkdtemp(); wrong = 0; n = 0


def said(good, label, note=""):
    global wrong
    wrong += not good
    print("%-5s %-88s %s" % ("ok" if good else "WRONG", label, note))


goal = os.path.join(tmp, "g")
put = lambda rel, text: (os.makedirs(os.path.dirname(os.path.join(goal, rel)), exist_ok=True), open(os.path.join(goal, rel), "w", encoding="utf-8").write(text))
put("proving-ground/goal.toml", 'statements = "G.Statements"\npermitted_axioms = ["propext", "Quot.sound", "Classical.choice"]\n')
put("proving-ground/problems/a.toml", 'id = "a"\nkind = "prove"\ntheorem = "G.a"\nstatement = "G.a.Statement"\n')
RAW = b"import G.Statements\n\ntheorem G.a : G.a.Statement := trivial\n"
group = os.path.join(tmp, "cgroup"); os.makedirs(group)
EVENTS = "low 0\nhigh 0\nmax 0\noom 0\noom_kill %d\noom_group_kill 0\n"


def answer(build=0, export=0, turned_away=(), killed=(), cgroup=True):
    """The answer step with stand-ins. `build` and `export` are the exit codes of the two steps (None is the time
    limit). `turned_away` and `killed` name the steps during which the group refused a process, or killed one."""
    global n
    n += 1; count = {"pids": 3, "oom": 0}   # a group that has refused processes before this answer: the count is not zero
    def write():
        open(os.path.join(group, "pids.events"), "w").write("max %d\n" % count["pids"]); open(os.path.join(group, "memory.events"), "w").write(EVENTS % count["oom"])
    def stand_in(cmd, goal_, timeout, stdout_to=None, watch=None):
        step = "export" if "leanexport" in cmd else "build"
        if step in turned_away: count["pids"] += 2
        if step in killed: count["oom"] += 1
        write()
        if stdout_to: open(stdout_to, "wb").write(b"an export\n")
        rc = export if step == "export" else build
        return rc, "", "" if rc == 0 else "error: Lean exited with code 134", 0.0
    write(); keep = (judge.in_sandbox, judge.CGROUP); judge.in_sandbox, judge.CGROUP = stand_in, (group if cgroup else "")
    try: return judge.build_answer(goal, "a", "proof", RAW, 60, os.path.join(tmp, "o%d" % n))
    finally: judge.in_sandbox, judge.CGROUP = keep


CASES = [
    ("a build that failed while the group refused a process is the limit", dict(build=1, turned_away={"build"}), ("rejected", "resource_limit")),
    ("a build that failed while it refused none does not build", dict(build=1), ("rejected", "build_failed")),
    ("a build that succeeded though the group refused a process is exported", dict(turned_away={"build"}), ("exported", None)),
    ("an export that failed while the group refused a process is the limit", dict(export=1, turned_away={"export"}), ("rejected", "resource_limit")),
    ("an export that failed while it refused none could not be exported", dict(export=1), ("rejected", "export_failed")),
    ("a process refused during the build, and an export that failed later, is the limit", dict(export=1, turned_away={"build"}), ("rejected", "resource_limit")),
    ("a build that ran out of time is a timeout, whatever the group refused", dict(build=None, turned_away={"build"}), ("rejected", "timeout")),
    ("an export that ran out of time is a timeout, whatever the group refused", dict(export=None, turned_away={"export"}), ("rejected", "timeout")),
    ("a build the memory limit killed is the memory's, though a process was refused too", dict(build=1, turned_away={"build"}, killed={"build"}), ("rejected", "resource_limit")),
    ("with no control group, a build that failed does not build", dict(build=1, turned_away={"build"}, cgroup=False), ("rejected", "build_failed")),
    ("with no control group, an answer that builds is exported", dict(cgroup=False), ("exported", None)),
    ("an answer that builds and is exported, with nothing refused", dict(), ("exported", None)),
]
for label, kw, want in CASES:
    r = answer(**kw); got = (r["state"], r.get("reason_code"))
    said(got == want, "answer step: " + label, "%s %s | %s" % (got[0], got[1] or "", r.get("message", "")[:60]))
r = answer(build=1, turned_away={"build"})
said("processes" in r["message"] and "memory" not in r["message"] and "build" not in r["message"], "answer step: the message of the limit names processes, and says nothing of a file that does not build", r["message"])
r = answer(build=1, turned_away={"build"}, killed={"build"})
said("memory" in r["message"], "answer step: when the memory limit killed the build, the message names the memory", r["message"])
r = answer(build=1)
said("processes" not in r["message"], "answer step: a file that does not build is not told about processes", r["message"][:60])

# ---- the count itself ----
keep = judge.CGROUP; judge.CGROUP = group
for text, want in [("max 0\n", 0), ("max 7\n", 7), ("max 12345\n", 12345), ("low 1\nmax 4\nhigh 9\n", 4), ("", None), ("max\n", None), ("maximum 4\n", None), ("max -1\n", None), ("max 4 5\n", None)]:
    open(os.path.join(group, "pids.events"), "w").write(text)
    said(judge.process_refusals() == want, "the count: %r is read as %s" % (text, want), str(judge.process_refusals()))
os.unlink(os.path.join(group, "pids.events"))
said(judge.process_refusals() is None, "the count: a group with no such file gives none")
judge.CGROUP = ""
said(judge.process_refusals() is None, "the count: no group gives none")
judge.CGROUP = keep

shutil.rmtree(tmp, ignore_errors=True)
print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
