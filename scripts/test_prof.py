"""Regression tests for the two Samply reports. Run with python3 scripts/test_prof.py."""

import unittest

from prof import summarize
from samply_data import weighted_stacks


def thread(name, stacks, deltas=None):
    # Two recursive calls to the same function below an unsymbolized root.
    return {
        "stringArray": ["root", name],
        "funcTable": {"resource": [-1, 0], "name": [0, 1]},
        "frameTable": {"func": [0, 1], "address": [-1, 100]},
        "resourceTable": {"lib": [0]},
        "stackTable": {"frame": [0, 1, 1], "prefix": [None, 0, 1]},
        "samples": {"stack": stacks, "threadCPUDelta": deltas},
    }


class ProfileTests(unittest.TestCase):
    def test_busy_worker_beats_longer_sleeping_thread(self):
        profile = {
            "meta": {"sampleUnits": {"threadCPUDelta": "us"}},
            "libs": [{"debugName": "kernel"}],
            "threads": [
                thread("sleep", [1, 1, 1], [1, 0, 0]),
                thread("busy", [2, None], [90, 10]),
                thread("other", [1], [9]),
            ],
        }
        unit, stacks = weighted_stacks(profile, {})
        selfc, incl = summarize(stacks)
        self.assertEqual(unit, "CPU us")
        self.assertEqual(selfc, {"busy": 90, "other": 9, "sleep": 1})
        self.assertEqual(incl["busy"], 90)
        self.assertEqual(incl["root"], 100)

    def test_no_cpu_deltas_uses_sample_counts_for_all_threads(self):
        a = thread("one", [1], [42])
        b = thread("two", [1, 1])
        b["samples"]["weight"] = [3, 2]
        profile = {"libs": [{"debugName": "kernel"}], "threads": [a, b]}
        unit, stacks = weighted_stacks(profile, {"kernel": [(99, "before"), (100, "entry")]})
        self.assertEqual(unit, "samples")
        self.assertEqual(list(stacks), [(n, 100, ["entry", "root"]) for n in [1, 3, 2]])


if __name__ == "__main__":
    unittest.main()
