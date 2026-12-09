#!/usr/bin/env python3
"""test_pin.py: the rule of pin.py as a table of cases. No network, no file. Each case that must not tag differs
from the case that tags in ONE thing."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pin

HEAD, OLD = "a" * 40, "b" * 40
run = lambda name, **kw: dict(dict(name=name, head_sha=HEAD, head_branch="master", event="push", status="completed", conclusion="success", run_number=10), **kw)
GREEN = [run("selftest"), run("lies"), run("goal-lies")]
TAGS = {"pin-11": "c" * 40, "pin-12": OLD, "v1": HEAD, "pin-x": HEAD}

assert pin.decide(HEAD, GREEN, TAGS) == ("tag", "pin-13"), pin.decide(HEAD, GREEN, TAGS)
assert pin.decide(HEAD, GREEN, {}) == ("tag", "pin-1")
assert pin.decide(HEAD, GREEN, {"pin-9": OLD, "pin-10": "d" * 40}) == ("tag", "pin-11")          # by number, not by spelling
# an older failed run of the same commit does not count once a newer one passed (a run made again)
assert pin.decide(HEAD, GREEN + [run("lies", conclusion="failure", run_number=9)], TAGS)[0] == "tag"

no = {
    "the commit is pinned already": (GREEN, dict(TAGS, **{"pin-12": HEAD})),
    "one of the three is missing": (GREEN[:2], TAGS),
    "one failed": ([run("selftest"), run("lies", conclusion="failure"), run("goal-lies")], TAGS),
    "one was cancelled": ([run("selftest"), run("lies"), run("goal-lies", conclusion="cancelled")], TAGS),
    "one still runs": ([run("selftest", status="in_progress", conclusion=None), run("lies"), run("goal-lies")], TAGS),
    "the newest run of one failed": (GREEN + [run("lies", conclusion="failure", run_number=11)], TAGS),
    "one passed on another commit only": ([run("selftest", head_sha=OLD), run("lies"), run("goal-lies")], TAGS),
    "one passed on a branch only": ([run("selftest", head_branch="work"), run("lies"), run("goal-lies")], TAGS),
    "one passed for a pull request only": ([run("selftest", event="pull_request"), run("lies"), run("goal-lies")], TAGS),
}
for name, (runs, tags) in no.items():
    got = pin.decide(HEAD, runs, tags)
    assert got[0] == "no", "tagged where it must not: %s: %s" % (name, got)
print("test_pin: 4 cases tag, %d cases do not" % len(no))
