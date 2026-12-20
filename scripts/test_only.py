"""Exercise the packed subset sweep without external corpora or executables."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class SubsetSweep(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.script = root / "tests/only/sweep.sh"
        self.script.parent.mkdir(parents=True)
        shutil.copy(Path(__file__).resolve().parents[1] / "tests/only/sweep.sh", self.script)
        self.adv = root / "tests/adv"
        self.adv.mkdir()
        (self.adv / "bad_vector.ndjson").touch()
        (root / "scripts").mkdir()

        def executable(name, code):
            p = root / name
            p.write_text("#!/bin/bash\n" + code + "\n")
            p.chmod(0o755)

        executable("scripts/capped", 'shift 2; exec "$@"')
        executable("susz", 'exit "${PACK_RC:-0}"')
        executable("checker", """
echo 'progress before the verdict'
if [[ "$1" = */bad_second.susz ]]; then
  echo accepted
  exit 0
elif [ "$1" != --only ]; then
  echo "${FULL_TEXT-rejected: x: type mismatch}"
  exit "${FULL_RC:-1}"
elif [ "$2" = x ]; then
  echo "${NAMED_TEXT-rejected: x: type mismatch}"
  exit "${NAMED_RC:-1}"
elif [ "$2" = last ]; then
  echo "${LAST_TEXT-checked: last (subset)}"
  if [ "$4" = 4 ]; then exit "${FOUR_RC:-${LAST_RC:-0}}"; fi
  exit "${LAST_RC:-0}"
fi
exit 3
""")
        self.script.with_name("indexbad.py").write_text("""
import os
import sys
if sys.argv[1] == os.getenv("FAIL_INDEX"):
    sys.exit(1)
if sys.argv[1] == "keys":
    print("x")
    print("last")
else:
    print(os.getenv("KIND", "1"))
""")

    def sweep(self, ok, **env):
        result = subprocess.run(["bash", self.script, "./checker", "./susz"],
                                env={"PATH": os.environ["PATH"], **env}, cwd=self.root,
                                text=True, capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0 if ok else 1, result.stdout + result.stderr)
        self.assertEqual("FAIL" in result.stdout, not ok, result.stdout)
        return result.stdout

    def test_rejected_and_admitted(self):
        self.assertIn("1 checked through", self.sweep(True))
        self.sweep(True, LAST_TEXT="rejected: last: wrong type", LAST_RC="1")
        self.sweep(True, LAST_TEXT="declined: resource limit", LAST_RC="2")
        self.sweep(False, KIND="5")
        self.sweep(True, KIND="5", LAST_TEXT="rejected: x: wrong type", LAST_RC="1")

    def test_unexpected_acceptance_cannot_hide_in_skipped_count(self):
        # Include another named rejection so an empty-sweep check alone
        # cannot catch the acceptance.
        (self.adv / "bad_second.ndjson").touch()
        self.assertIn("FAIL sweep bad_second: full check (exit 0): accepted", self.sweep(False))

    def test_wrong_or_missing_status(self):
        for env in ({"FULL_RC": "137"}, {"FULL_RC": "0"}, {"FULL_TEXT": ""},
                    {"NAMED_RC": "142"}, {"NAMED_RC": "0"}, {"NAMED_TEXT": "accepted"},
                    {"LAST_RC": "1"}, {"FOUR_RC": "137"}, {"FOUR_RC": "142"},
                    {"LAST_TEXT": "checked:"}, {"LAST_TEXT": "checked: other (subset)"},
                    {"LAST_TEXT": "accepted"}, {"LAST_TEXT": "rejected: x: message"}):
            with self.subTest(env=env):
                self.sweep(False, **env)

    def test_only_the_known_nonterminating_last_target_can_time_out(self):
        (self.adv / "bad_vector.ndjson").rename(self.adv / "bad_omega_first.ndjson")
        self.sweep(True, LAST_TEXT="", LAST_RC="142")
        self.sweep(False, LAST_TEXT="", LAST_RC="137")
        self.sweep(False, NAMED_RC="142")
        self.sweep(False, FULL_RC="142")

    def test_index_errors_and_empty_sweeps(self):
        self.sweep(False, FAIL_INDEX="keys")
        self.sweep(False, FAIL_INDEX="kindof")
        self.sweep(False, PACK_RC="1")
        self.sweep(False, PACK_RC="137")
        (self.adv / "bad_vector.ndjson").unlink()
        self.sweep(False)


if __name__ == "__main__":
    unittest.main()
