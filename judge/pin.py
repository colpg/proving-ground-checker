#!/usr/bin/env python3
"""pin.py: should master get the next pin tag? Used by the `pin` workflow; importing it does nothing but define these.

A pin (`pin-N`) is the tag The Colony's judge names. Until 2026-12-07 a maintainer tagged it by hand after reading
that self-test, lies and goal-lies had passed on master. The rule needs no judgement, so the workflow applies it:

  decide(head, runs, tags)   `head` is master's commit. `runs` are workflow runs as GitHub lists them (name, head_sha,
                             head_branch, event, status, conclusion, run_number). `tags` maps tag name to commit.
                             Returns ("tag", "pin-N") when, for EACH of REQUIRED, the newest run for a push of `head`
                             to master is completed with success, and `head` carries no pin yet; N is one more
                             than the largest pin there is. Otherwise ("no", why).

  pin.py HEAD RUNS_JSON TAGS_JSON    prints the name to tag and exits 0, or prints why not and exits 3.

Moving production to a new pin stays a person's act on The Colony's side: a tag changes nothing by itself."""
import json, re, sys

REQUIRED = ("selftest", "lies", "goal-lies")
_PIN = re.compile(r"^pin-(\d+)$")


def decide(head, runs, tags):
    for name, sha in tags.items():
        if _PIN.match(name) and sha == head: return ("no", "master at %s is %s already" % (head[:7], name))
    for want in REQUIRED:
        mine = [r for r in runs if r.get("name") == want and r.get("head_sha") == head and r.get("head_branch") == "master" and r.get("event") == "push"]
        if not mine: return ("no", "no run of %s for a push of %s to master" % (want, head[:7]))
        newest = max(mine, key=lambda r: r.get("run_number", 0))
        if newest.get("status") != "completed": return ("no", "%s has not finished on %s" % (want, head[:7]))
        if newest.get("conclusion") != "success": return ("no", "%s ended %s on %s" % (want, newest.get("conclusion"), head[:7]))
    numbers = [int(m.group(1)) for m in map(_PIN.match, tags) if m]
    return ("tag", "pin-%d" % (max(numbers) + 1 if numbers else 1))


if __name__ == "__main__":
    assert len(sys.argv) == 4, __doc__
    what, word = decide(sys.argv[1], json.load(open(sys.argv[2], encoding="utf-8")), json.load(open(sys.argv[3], encoding="utf-8")))
    print(word); sys.exit(0 if what == "tag" else 3)
