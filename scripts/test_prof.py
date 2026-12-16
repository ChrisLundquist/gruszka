"""Regression tests for the two Samply reports. Run with python3 scripts/test_prof.py."""

import unittest

from prof import summarize
from samply_data import _symbol_table, weighted_stacks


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
        unit, stacks = weighted_stacks(profile, [[]])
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
        unit, stacks = weighted_stacks(profile, [[(99, "before", 1), (100, "entry", 1)]])
        self.assertEqual(unit, "samples")
        self.assertEqual(list(stacks), [(n, 100, ["entry", "root"]) for n in [1, 3, 2]])

    def test_other_image_rvas_are_hidden_but_keep_their_cpu_weight(self):
        a = thread("one", [1], [8])
        b = thread("two", [1], [5])
        b["resourceTable"]["lib"] = [1]
        libs = [{"debugName": "kernel", "codeId": x} for x in ("A", "B")]
        sidecar = {
            "string_table": ["foo", "bar"],
            "data": [
                {"debug_name": "kernel", "code_id": code,
                 "symbol_table": [{"rva": 100, "size": 4, "symbol": i}]}
                for i, code in enumerate(("a", "b"))
            ],
        }
        profile = {"libs": libs, "threads": [a, b]}
        tables = [_symbol_table(lib, sidecar) for lib in libs]
        _, stacks = weighted_stacks(profile, tables, address_filter=lambda lib: lib["codeId"] == "A")
        self.assertEqual(list(stacks), [(8, 100, ["foo", "root"]), (5, None, ["bar", "root"])])
        with self.assertRaisesRegex(ValueError, "does not match"):
            weighted_stacks(profile, tables, address_filter=lambda lib: lib["codeId"] == "C")

    def test_missing_symbol_does_not_inherit_preceding_name(self):
        profile = {"libs": [{"debugName": "kernel"}], "threads": [thread("unknown", [1], [1])]}
        _, stacks = weighted_stacks(profile, [[(96, "previous", 4), (104, "next", 4)]])
        self.assertEqual(list(stacks), [(1, 100, ["unknown", "root"])])

    def test_no_matching_image_does_not_guess_by_name(self):
        lib = {"debugName": "kernel", "codeId": "bb"}
        entry = {"debug_name": "kernel", "code_id": "aa",
                 "symbol_table": [{"rva": 100, "size": 4, "symbol": 0}]}
        sidecar = {"string_table": ["wrong"], "data": [entry]}
        self.assertFalse(_symbol_table(lib, sidecar))
        sidecar["data"].append(dict(entry, code_id="cc"))
        self.assertFalse(_symbol_table({"debugName": "kernel"}, sidecar))

    def test_missing_resource_and_zero_cpu_use_sample_count(self):
        a = thread("unresolved", [1, 1], [0, 0])
        a["resourceTable"]["lib"] = [None]
        profile = {"libs": [{"debugName": "kernel"}], "threads": [a]}
        unit, stacks = weighted_stacks(profile, [[]], address_filter=lambda lib: True)
        self.assertEqual(unit, "samples")
        self.assertEqual(list(stacks), [(1, None, ["unresolved", "root"])] * 2)


if __name__ == "__main__":
    unittest.main()
