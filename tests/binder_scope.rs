//! A variable is not handed out again while a type or value that mentions
//! it is still being reduced. Each file proves `False` if it is: from a Pi's
//! body type, from a function type's sort (both Arena
//! `bugs/binder-local-reuse*`), and from a reduction put off until its
//! binder is closed (tests/adv-base/BinderReuseDeep.lean).
use std::process::Command;

#[test]
fn released_variables_are_not_reused_too_early() {
    for case in ["", "_value", "_deep"] {
        for workers in ["1", "4"] {
            let file = format!("tests/adv/bad_binder_reuse{case}.ndjson");
            let output = Command::new(env!("CARGO_BIN_EXE_gruszka")).args([&file, workers]).output().unwrap();
            let out = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(1), "{file} {out}");
            assert!(out.starts_with("rejected: constEqId:"), "{file} {out}");
        }
    }
}
