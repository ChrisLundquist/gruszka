// Kompot end to end on a small export: --brew, `susz::carry::carry`, then
// --drink with the sample's allow-lists derived from the Susz file
// (susz::allow::Allow, from the load's terms): none with --kompot-sample 0, every carried
// declaration trapped with a sample as large as the carried ones.

use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_gruszka");

fn tmp(name: &str) -> String {
    std::env::temp_dir()
        .join(format!("gruszka-kompot-{}-{name}", std::process::id()))
        .to_string_lossy()
        .into_owned()
}

/// Exit status, stdout and stderr; without the allow-list cross-check.
fn run(args: &[&str]) -> (i32, String, String) {
    run_check(args, false)
}

/// `run`, with `GRUSZKA_KOMPOT_ALLOW_CHECK` set when `check`.
fn run_check(args: &[&str], check: bool) -> (i32, String, String) {
    let mut c = Command::new(BIN);
    c.args(args).env_remove("GRUSZKA_KOMPOT_ALLOW_CHECK");
    if check {
        c.env("GRUSZKA_KOMPOT_ALLOW_CHECK", "1");
    }
    let o = c.output().unwrap();
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

#[test]
fn a_sample_of_zero_traps_nothing_and_a_full_one_traps_every_carried_declaration() {
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/adv/good_cases_direct_second_field.ndjson"
    );
    let (s, _) = susz::pack::pack_to_vec(
        src,
        &susz::pack::Options { threads: 1 },
    )
    .unwrap();
    let sp = tmp("x.susz");
    std::fs::write(&sp, &s).unwrap();
    let (k, k2) = (tmp("x.kompot"), tmp("x2.kompot"));
    let (rc, out, err) = run(&["--brew", &k, &sp, "1"]);
    assert_eq!(rc, 0, "{out}{err}");
    let kk = susz::kompot::Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
    let (kc, sum) = susz::carry::carry(&s, &kk, &s, 1).unwrap();
    assert!(sum.carried > 0);
    std::fs::write(&k2, kc.to_bytes()).unwrap();
    // no sample: nothing trapped, no allow-list derived
    let (rc, out, err) = run(&["--drink", &k2, "--kompot-sample", "0", &sp, "1"]);
    assert_eq!(rc, 0, "{out}{err}");
    assert!(
        out.contains(&format!("{} carried from", sum.carried)),
        "{out}"
    );
    assert!(err.contains("a sample of 0"), "{err}");
    assert!(!err.contains("allow-lists"), "{err}");
    // every carried declaration in the sample, each trapped with its
    // derived allow-list, all accepted
    let (rc, out, err) = run(&[
        "--drink",
        &k2,
        "--kompot-sample",
        "1000000",
        "--kompot-seed",
        "1",
        &sp,
        "1",
    ]);
    assert_eq!(rc, 0, "{out}{err}");
    assert!(out.contains(" 0 carried from"), "{out}");
    assert!(
        err.contains(&format!("allow-lists of {} declarations", sum.carried)),
        "{err}"
    );
    // the cross-check is not a setting: K brewed without it is drunk with
    // it, and the load's allow-lists equal the file's (`allow-check`)
    #[cfg(feature = "allow-check")]
    {
        let (rc, out, err) = run_check(
            &[
                "--drink",
                &k2,
                "--kompot-sample",
                "1000000",
                "--kompot-seed",
                "1",
                &sp,
                "1",
            ],
            true,
        );
        assert_eq!(rc, 0, "{out}{err}");
        assert!(
            err.contains(&format!(
                "allow check: {} carried declarations",
                sum.carried
            )) && err.contains(" 0 mismatches"),
            "{err}"
        );
    }
    for f in [&sp, &k, &k2] {
        let _ = std::fs::remove_file(f);
    }
}

/// The identity on P x shares the second binder's domain with its type
/// in one export and repeats it at a different expression id in the other.
/// A different result or binder family Q must invalidate the trace.
#[test]
fn carry_across_changes_in_binder_sharing() {
    let pack = |name: &str| {
        let path = format!("{}/tests/adv/{name}.ndjson", env!("CARGO_MANIFEST_DIR"));
        susz::pack::pack_to_vec(&path, &susz::pack::Options { threads: 1 }).unwrap().0
    };
    let shared = pack("good_kompot_shared_domain");
    let copied = pack("good_kompot_copied_domain");
    assert_ne!(shared, copied);
    let src = tmp("binder.susz");
    let dst = tmp("binder-next.susz");
    let k = tmp("binder.kompot");
    let k2 = tmp("binder-next.kompot");
    for (before, after, bad) in [
        (&shared, &copied, "bad_kompot_copied_domain"),
        (&copied, &shared, "bad_kompot_shared_domain"),
    ] {
        std::fs::write(&src, before).unwrap();
        let (rc, out, err) = run(&["--brew", &k, &src, "1"]);
        assert_eq!(rc, 0, "{out}{err}");
        let original = susz::kompot::Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
        for (target, changed) in [(after, false), (&pack(bad), true)] {
            std::fs::write(&dst, target).unwrap();
            let (next, stats) = susz::carry::carry(before, &original, target, 1).unwrap();
            // The three axioms always carry. Only an unchanged probe can carry.
            let n = if changed { 3 } else { 4 };
            assert_eq!((stats.carried, stats.carried_trace), (n, n));
            std::fs::write(&k2, next.to_bytes()).unwrap();
            let sample = if changed { "0" } else { "4" };
            let (rc, out, err) = run(&["--drink", &k2, "--kompot-sample", sample, &dst, "1"]);
            if changed {
                assert_eq!(rc, 1, "{out}{err}");
                assert!(out.starts_with("rejected: probe:"), "{out}");
            } else {
                assert_eq!(rc, 0, "{out}{err}");
                assert!(out.contains("4 checked, 0 carried from"), "{out}");
                assert!(err.contains("allow-lists of 4 declarations"), "{err}");
            }
        }
    }
    for path in [src, dst, k, k2] {
        let _ = std::fs::remove_file(path);
    }
}
