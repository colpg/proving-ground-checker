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


if __name__ == "__main__":
    unittest.main()
