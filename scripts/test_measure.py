"""Exercise the benchmark lock and timer without large Lean exports."""

import os
from pathlib import Path
import subprocess
import sys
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

    def measure(self, workers="1", runs="1", verdict="accepted", status=0, mode="ok", args=""):
        src = self.root / "example input"
        src.touch(exist_ok=True)
        checker = self.script("fake checker", r"""
printf '%s\n' "$@" >> arguments
echo 'accepted' >&2
echo '0.99 real' >&2
echo "$ANSWER"
exit "$STATUS"
""")
        # Emulate time using the actual argv received by the cap program.
        cap = self.script("fake cap", r"""
shift 2
[ "$1" = /usr/bin/time ] && [ "$2" = -o ] || exit 70
stats=$3
case $4 in
    -l) shift 4 ;;
    -f) shift 5 ;;
    *) exit 71 ;;
esac
if [ "$MODE" != stale ] || [ ! -e measured ]; then
    echo '0.00 real' > "$stats"
    echo '3000000000 instructions retired' >> "$stats"
    if [ "$MODE" != cycles ]; then
        echo '2000000000 cycles elapsed' >> "$stats"
    fi
    echo '1048576 peak memory footprint' >> "$stats"
    if [ "$MODE" != missing ]; then
        echo '2097152 maximum resident set size' >> "$stats"
    fi
    touch measured
fi
exec "$@"
""")
        self.env.update(CAP=cap, BIN=checker, ANSWER=verdict, STATUS=str(status),
                        MODE=mode, ARGS=args)
        p = self.invoke(self.runner.with_name("measure.sh"), src, workers, runs)
        self.assertFalse(self.lock.exists())
        return p

    def test_batch_keeps_literal_arguments_and_uses_timer_output_only(self):
        (self.root / "Foo.hit").touch()
        p = self.measure("1\n4", "02", args="--only\nFoo.*")
        self.assertEqual(p.returncode, 0, p.stderr)
        rows = [line for line in p.stdout.splitlines() if line.startswith("workers ")]
        self.assertEqual([row.split()[1] for row in rows], ["1", "1", "4", "4"])
        self.assertTrue(all("0.00 s" in row and row.endswith("  accepted") for row in rows))
        argv = (self.root / "arguments").read_text().splitlines()
        expected = ["--only", "Foo.*", str(self.root / "example input")]
        self.assertEqual(argv, [arg for w in ("1", "1", "4", "4") for arg in expected + [w]])
        if sys.platform == "darwin":
            self.assertIn("3.00 G", rows[0])
            self.assertIn("2.00 G", rows[0])
            self.assertIn("1 MiB", rows[0])

    def test_valid_verdicts(self):
        for code, v in [(1, r"rejected: Foo\nBar"), (2, "declined: input"),
                        (2, "index invalid: section"), (0, "checked: Foo (subset)"),
                        (0, "accepted (12 checked, 2 carried from abc)")]:
            with self.subTest(verdict=v):
                p = self.measure(status=code, verdict=v)
                self.assertEqual(p.returncode, 0, p.stderr)
                self.assertTrue(p.stdout.endswith("  " + v + "\n"), p.stdout)

    def test_no_misleading_rows(self):
        for code, v in [(137, "accepted"), (142, "accepted"), (1, "accepted"),
                        (0, "rejected: broken"), (0, ""), (0, "accepted (invalid)")]:
            with self.subTest(code=code, verdict=v):
                p = self.measure(status=code, verdict=v)
                self.assertNotEqual(p.returncode, 0)
                self.assertNotIn("workers ", p.stdout)

    def test_partial_counters(self):
        p = self.measure(mode="missing")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Missing timing data", p.stderr)
        self.assertNotIn("workers ", p.stdout)

    @unittest.skipUnless(sys.platform == "darwin", "macOS hardware counters")
    def test_missing_cycles(self):
        p = self.measure(mode="cycles")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Missing timing data", p.stderr)
        self.assertNotIn("workers ", p.stdout)

    def test_never_reuse_previous_counters(self):
        p = self.measure(runs="2", mode="stale")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Missing timing data", p.stderr)
        self.assertEqual(p.stdout.count("workers "), 1)

    def test_invalid_batch(self):
        for ws, n in [(" ", "1"), ("0", "1"), ("4 x", "1"), ("1", "0"),
                      ("1", "9223372036854775808")]:
            with self.subTest(workers=ws, runs=n):
                p = self.measure(ws, n)
                self.assertNotEqual(p.returncode, 0)
                self.assertFalse(p.stdout)
        measure = self.runner.with_name("measure.sh")
        src = self.root / "missing"
        self.assertNotEqual(self.invoke(measure, src).returncode, 0)
        os.mkfifo(src)
        self.assertNotEqual(self.invoke(measure, src).returncode, 0)
        self.assertFalse(self.lock.exists())


if __name__ == "__main__":
    unittest.main()
