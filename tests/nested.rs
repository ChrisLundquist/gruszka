//! Regression cases from scripts/nested_vectors.py.
use std::process::Command;
use susz::digest::{self, View};
use susz::kompot::{Kompot, Outcome};

fn checker(args: &[&str], code: i32, prefix: &str) {
    let output = Command::new(env!("CARGO_BIN_EXE_gruszka"))
        .args(args)
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&output.stdout);
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(code), "{args:?} {out}{err}");
    assert!(out.starts_with(prefix), "{args:?} {out}{err}");
}

#[test]
fn occurrence_lookup_and_recursor_replay() {
    for case in ["binder", "let", "mdata", "mutual"] {
        checker(&[&format!("tests/adv/good_nested_{case}.ndjson"), "1"], 0, "accepted");
        for suffix in ["count", "rec"] {
            checker(&[&format!("tests/adv/bad_nested_{case}_{suffix}.ndjson"), "1"], 1, "rejected:");
        }
    }
    for case in ["binder_name", "shared", "shared_let", "replay_binder", "replay_let_name"] {
        checker(&[&format!("tests/adv/good_nested_{case}.ndjson"), "1"], 0, "accepted");
    }
    // the let that is compared lies in a proof
    checker(&["tests/adv/good_ind_proof_let.ndjson", "1"], 0, "accepted");
    checker(&["tests/adv/bad_ind_proof_let.ndjson", "1"], 1, "rejected:");
    for case in ["replay_nondep", "replay_let"] {
        checker(&[&format!("tests/adv/bad_nested_{case}.ndjson"), "1"], 1, "rejected:");
    }
}

fn pack(case: &str) -> Vec<u8> {
    susz::pack::pack_to_vec(
        &format!("tests/adv/{case}.ndjson"),
        &susz::pack::Options { threads: 1 },
    )
    .unwrap()
    .0
}

fn kernel_digest(b: &[u8]) -> digest::Hash {
    digest::susz_view(b, View::Kernel, false, &mut |_| Ok(())).unwrap().digest
}

fn static_key(b: &[u8]) -> susz::statickey::Key {
    let p = susz::parts::parts(b, 1).unwrap();
    let named = susz::parts::named(b, 1).unwrap();
    susz::statickey::keys(&p, &named).key.last().unwrap().unwrap()
}

#[test]
fn kompot_does_not_skip_a_changed_nested_block() {
    let tmp = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let sp = tmp.join(format!("nested-{}.susz", std::process::id()));
    let kp = sp.with_extension("kompot");
    let (s, k) = (sp.to_str().unwrap(), kp.to_str().unwrap());
    for (good, changes) in [
        ("good_nested_shared", ["binder", "name"]),
        ("good_nested_shared_let", ["let", "let_name"]),
    ] {
        let bytes = pack(good);
        std::fs::write(s, &bytes).unwrap();
        checker(&["--brew", k, s, "1"], 0, "accepted");
        let brewed = Kompot::read(&std::fs::read(k).unwrap()).unwrap();
        let (same, _) = susz::carry::carry(&bytes, &brewed, &bytes, 1).unwrap();
        assert_eq!(same.outcomes.last(), Some(&Outcome::Carried));
        for change in changes {
            let other = pack(&format!("bad_nested_merged_{change}"));
            // Compatibility forces the kernel digest to keep ignoring
            // binder annotations. The verdict demonstrably differs.
            assert_eq!(kernel_digest(&bytes) == kernel_digest(&other), change != "let");
            assert_ne!(digest::of_susz(&bytes).unwrap(), digest::of_susz(&other).unwrap());
            assert_ne!(static_key(&bytes), static_key(&other));
            let (carried, _) = susz::carry::carry(&bytes, &brewed, &other, 4).unwrap();
            assert_eq!(carried.outcomes, [Outcome::Carried, Outcome::ToCheck]);
            std::fs::write(s, &other).unwrap();
            std::fs::write(k, carried.to_bytes()).unwrap();
            checker(&["--drink", k, "--kompot-sample", "0", s, "1"], 1, "rejected:");
        }
    }
    std::fs::remove_file(sp).unwrap();
    std::fs::remove_file(kp).unwrap();
}
