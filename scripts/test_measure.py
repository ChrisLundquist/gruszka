"""Exercise the benchmark lock and timer without large Lean exports."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class MeasurementTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.work = self.root / "new work"
        self.lock = self.work / "measure.lock"
        self.env = dict(PATH=f"{self.root}:{os.environ['PATH']}", GRUSZKA_WORK=str(self.work))
        self.runner = Path(__file__).resolve().parent / "withlock.sh"

    def script(self, name, body):
        p = self.root / name
        p.write_text("#!/bin/bash\n" + body + "\n")
        p.chmod(0o755)
        return str(p)

    def invoke(self, *args):
        return subprocess.run(args, cwd=self.root, env=self.env, capture_output=True,
                              text=True, timeout=4)

    def test_fresh_work_directory_and_exit_status(self):
        cmd = self.script("check", """
test -d "$GRUSZKA_WORK/measure.lock" || exit 1
exit 17""")
        p = self.invoke(self.runner, cmd)
        self.assertEqual(p.returncode, 17, p.stderr)
        self.assertTrue(self.work.is_dir())
        self.assertFalse(self.lock.exists())

    def test_wait_for_owner(self):
        self.lock.mkdir(parents=True)
        # Simulate the owner finishing during the first wait.
        self.script("sleep", 'rmdir "$GRUSZKA_WORK/measure.lock" && touch waited')
        p = self.invoke(self.runner, "/bin/echo", "ran")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(p.stdout, "ran\n")
        self.assertTrue((self.root / "waited").exists())
        self.assertFalse(self.lock.exists())

    def test_release_just_after_failed_mkdir(self):
        self.script("mkdir", """
if [ "$2" = "$GRUSZKA_WORK/measure.lock" ] && [ ! -e released ]; then
    touch released
    exit 1
fi
exec /bin/mkdir "$@"
""")
        p = self.invoke(self.runner, "/bin/echo", "ran")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertTrue((self.root / "released").exists())
        self.assertFalse(self.lock.exists())

    def test_lock_file_is_an_error(self):
        self.work.mkdir()
        self.lock.write_text("untouched")
        p = self.invoke(self.runner, "/bin/echo", "ran")
        self.assertNotEqual(p.returncode, 0)
        self.assertFalse(p.stdout)
        self.assertEqual(self.lock.read_text(), "untouched")


if __name__ == "__main__":
    unittest.main()
