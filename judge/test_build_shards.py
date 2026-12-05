"""Honest serial-vs-parallel coverage on a synthetic goal; requires no Lean install."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import build_shards as shards
import goal_check as gc


class BuildCoverage(unittest.TestCase):
    def test_thresholds_and_partition(self):
        for size, workers in ((0, 1), (48, 1), (49, 2), (147, 4), (600, 4)):
            names = ["Proofs/p%d.lean" % n for n in range(size)]
            planned = shards.plan(names)
            self.assertEqual(len(planned), workers)
            self.assertCountEqual((n for i in range(workers) for n in names[i::workers]), names)

    def test_serial_equals_collected_parts_and_missing_part_is_not_success(self):
        with tempfile.TemporaryDirectory() as path:
            root = Path(path); proofs = root / "Proofs"; proofs.mkdir()
            for i in range(147): (proofs / ("p%d.lean" % i)).touch()
            names = gc.answers_in(path); specs = shards.plan(names)
            calls = []
            def build(args, *a, **kw):
                calls.append(args[-1])
                return (1 if args[-1] == "Proofs.p8" else 0, "", "", .01)
            with (patch.object(gc, "precheck", return_value=(None, {})),
                  patch.object(gc.judge, "controls", return_value=(True, {})),
                  patch.object(gc.judge, "oom_kills", return_value=0),
                  patch.object(gc.judge, "in_sandbox", side_effect=build),
                  patch("builtins.print")):
                serial = gc.plain_build(path, 30, 6000)
                reference = calls[:]; calls.clear()
                for i in range(len(specs)):
                    part = gc.plain_build(path, 30, 6000, i)
                    directory = root / ("plain-build-%d" % i); directory.mkdir()
                    (directory / "build.json").write_text(json.dumps(part))
            combined = shards.collect(root, specs, gc.BUILD_KIND)
            self.assertCountEqual(calls, reference)
            self.assertEqual(combined["files"], 147)
            self.assertEqual(combined["not_building"], serial["not_building"])
            f = root / "plain-build-0/build.json"; piece = json.loads(f.read_text())
            piece["not_reached"] = [names[0]]; f.write_text(json.dumps(piece))
            self.assertEqual(shards.collect(root, specs, gc.BUILD_KIND)["not_reached"], [names[0]])
            piece["shard"] = specs[1]; f.write_text(json.dumps(piece))
            with self.assertRaises(ValueError): shards.collect(root, specs, gc.BUILD_KIND)
            f.unlink()
            with self.assertRaises(FileNotFoundError): shards.collect(root, specs, gc.BUILD_KIND)


class CollectRefuses(unittest.TestCase):
    """Each check of `collect`, of the worker's own number and of what the report step reads, seen to refuse.
    A receipt here is what an honest worker of a goal with 147 answers writes; each test changes one thing."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.root = Path(self.tmp.name)
        self.names = ["Proofs/p%d.lean" % n for n in range(147)]; self.specs = shards.plan(self.names)
        self.assertEqual(len(self.specs), 4)

    def tearDown(self): self.tmp.cleanup()

    def receipts(self, specs=None, **change):
        """Writes one honest receipt per worker; `change` maps a worker's number to the fields altered in its receipt."""
        for i, spec in enumerate(specs or self.specs):
            part = {"kind": gc.BUILD_KIND, "state": "done", "shard": spec, "files": spec["files"], "not_building": [], "not_reached": []}
            part.update(change.get("w%d" % i, {}))
            d = self.root / ("plain-build-%d" % i); d.mkdir(exist_ok=True); (d / "build.json").write_text(json.dumps(part))
        return specs or self.specs

    def collect(self, specs=None): return shards.collect(self.root, self.specs if specs is None else specs, gc.BUILD_KIND)

    def test_the_honest_receipts_are_taken(self):
        self.receipts(); got = self.collect()
        self.assertEqual((got["state"], got["files"], got["workers"], got["not_building"], got["not_reached"]), ("done", 147, 4, [], []))

    def test_a_plan_of_no_worker_or_of_five(self):
        self.receipts()
        with self.assertRaisesRegex(ValueError, "missing build inventory"): self.collect([])
        five = [dict(s, count=5) for s in self.specs] + [{"index": 4, "count": 5, "files": 0, "digest": shards.digest([])}]
        self.receipts(five)
        with self.assertRaisesRegex(ValueError, "missing build inventory"): self.collect(five)

    def test_a_plan_whose_numbers_do_not_fit(self):
        swapped = [dict(self.specs[0], index=1)] + self.specs[1:]; self.receipts(swapped)
        with self.assertRaisesRegex(ValueError, "inconsistent build inventory"): self.collect(swapped)
        three = [dict(s, count=3) for s in self.specs]; self.receipts(three)
        with self.assertRaisesRegex(ValueError, "inconsistent build inventory"): self.collect(three)

    def test_a_receipt_too_large_to_read(self):
        self.receipts(w2={"padding": "x" * 2_100_000})
        with self.assertRaisesRegex(ValueError, "oversized shard receipt"): self.collect()

    def test_a_receipt_of_another_kind_or_of_a_worker_that_did_not_finish(self):
        for change in ({"kind": "proving-ground.verdict.v1"}, {"state": "fault"}, {"state": "refused"}):
            self.receipts(w1=change)
            with self.assertRaisesRegex(ValueError, "incomplete build worker 1"): self.collect()

    def test_a_worker_whose_count_of_files_is_not_the_plan_s(self):
        for files in (self.specs[3]["files"] + 1, self.specs[3]["files"] - 1, str(self.specs[3]["files"]), True):
            self.receipts(w3={"files": files})
            with self.assertRaisesRegex(ValueError, "incomplete build worker 3"): self.collect()

    def test_a_worker_s_lists_that_are_not_lists_of_its_own_files(self):
        one = self.specs[0]["files"]
        for change in ({"not_building": "Proofs/p0.lean"}, {"not_reached": None}, {"not_building": [7]}, {"not_reached": [["Proofs/p0.lean"]]},
                       {"not_building": ["Proofs/p0.lean", "Proofs/p0.lean"]}, {"not_building": ["Proofs/p0.lean"], "not_reached": ["Proofs/p0.lean"]},
                       {"not_building": ["Proofs/x%d.lean" % i for i in range(one + 1)]}):
            self.receipts(w0=change)
            with self.assertRaisesRegex(ValueError, "invalid coverage on worker 0", msg=str(change)[:60]): self.collect()

    def test_a_file_that_two_workers_name(self):
        self.receipts(w0={"not_building": ["Proofs/p0.lean"]}, w1={"not_reached": ["Proofs/p0.lean"]})
        with self.assertRaisesRegex(ValueError, "overlapping shard reports"): self.collect()

    def test_a_worker_s_number_outside_the_plan(self):
        proofs = self.root / "Proofs"; proofs.mkdir()
        for i in range(147): (proofs / ("p%d.lean" % i)).touch()
        built = []
        with (patch.object(gc, "precheck", return_value=(None, {})), patch.object(gc.judge, "controls", return_value=(True, {})),
              patch.object(gc.judge, "oom_kills", return_value=0), patch.object(gc.judge, "in_sandbox", side_effect=lambda a, *x, **k: (built.append(a[-1]), (0, "", "", .01))[1]),
              patch("builtins.print")):
            for number in (4, 5, -1, -4):
                got = gc.plain_build(str(self.root), 30, 6000, number)
                self.assertEqual((got["state"], got.get("reason_code")), ("fault", "build_inventory"), number)
            self.assertEqual(built, [], "a worker outside the plan built something")
            self.assertEqual(gc.plain_build(str(self.root), 30, 6000, 3)["state"], "done")

    def test_a_plan_that_is_set_is_never_answered_from_a_single_file(self):
        single = self.root / "build.json"                       # the workers' receipts are looked for beside it
        honest = {"kind": gc.BUILD_KIND, "state": "done", "files": 3, "not_building": [], "not_reached": []}; single.write_text(json.dumps(honest))
        self.assertEqual(gc.read_build(str(single), {}), honest)                         # no plan: the one job's file is what there is
        for plan in ("", "null", "[]", "not json", "{}"):
            self.assertIsNone(gc.read_build(str(single), {"BUILD_PLAN": plan}), repr(plan))
        self.receipts()
        got = gc.read_build(str(single), {"BUILD_PLAN": json.dumps(self.specs)})
        self.assertEqual((got["state"], got["workers"], got["files"]), ("done", 4, 147))
        self.assertIsNone(gc.read_build(None, {})); self.assertIsNone(gc.read_build(str(self.root / "nothing.json"), {}))


if __name__ == "__main__":
    unittest.main()
