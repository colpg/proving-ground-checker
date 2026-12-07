"""Partition plain rebuilding, never mathematical judgement. The planner reads filenames, not Lean."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(names):
    return hashlib.sha256("\n".join(names).encode("utf-8")).hexdigest()


def plan(names):
    """Small goals use one runner; the four-runner ceiling bounds simultaneous machines."""
    count = min(4, max(1, (len(names) + 47) // 48))
    return [{"index": i, "count": count, "files": len(names[i::count]), "digest": digest(names[i::count])}
            for i in range(count)]


def collect(root, planned, build_kind):
    """A missing, stale or incomplete worker is not an empty, successful worker."""
    if not isinstance(planned, list) or not 1 <= len(planned) <= 4:
        raise ValueError("missing build inventory")
    broken, late, carried = [], [], set()
    for index, spec in enumerate(planned):
        if spec["index"] != index or spec["count"] != len(planned):
            raise ValueError("inconsistent build inventory")
        file = root / ("plain-build-%d" % index) / "build.json"
        if file.stat().st_size > 2_000_000:
            raise ValueError("oversized shard receipt")
        part = json.loads(file.read_text())
        if (part.get("kind") != build_kind or part.get("state") != "done" or part.get("shard") != spec
                or type(part.get("files")) is not int or part["files"] != spec["files"]):
            raise ValueError("incomplete build worker %d" % index)
        failed, missed = part["not_building"], part["not_reached"]
        if (not isinstance(failed, list) or not isinstance(missed, list)
                or not all(isinstance(n, str) for n in failed + missed)
                or len(set(failed + missed)) != len(failed + missed)
                or len(failed) + len(missed) > part["files"]):
            raise ValueError("invalid coverage on worker %d" % index)
        broken.extend(failed)
        late.extend(missed)
        # The large answers, which no worker builds and every worker names. What one worker names is enough.
        named = part.get("carried_over", [])
        if not isinstance(named, list) or not all(isinstance(n, str) for n in named) or len(named) > 2000:
            raise ValueError("invalid list of large answers on worker %d" % index)
        carried.update(named)
    if len(set(broken + late)) != len(broken) + len(late):
        raise ValueError("overlapping shard reports")
    made = {"kind": build_kind, "state": "done", "files": sum(s["files"] for s in planned),
            "workers": len(planned), "not_building": sorted(broken), "not_reached": sorted(late)}
    return dict(made, carried_over=sorted(carried)) if carried else made


def main():
    import goal_check as checker

    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    make = sub.add_parser("plan")
    make.add_argument("goal")
    merge = sub.add_parser("collect")
    merge.add_argument("root", type=Path)
    args = parser.parse_args()
    if args.command == "plan":
        print(json.dumps(plan(checker.answers_in(args.goal)), separators=(",", ":")))
        return
    import os
    try:
        result = collect(args.root, json.loads(os.environ.get("BUILD_PLAN") or "null"), checker.BUILD_KIND)
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        result = {"kind": checker.BUILD_KIND, "state": "fault"}
    print(json.dumps(result))


if __name__ == "__main__":
    main()
