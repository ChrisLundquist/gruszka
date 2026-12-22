//! Acceptance alone cannot distinguish a validated shortcut from unfolding.

use std::process::Command;

fn check(file: &str, accepted: bool, native: &str) {
    let output = Command::new(env!("CARGO_BIN_EXE_gruszka"))
        .env("GRUSZKA_NAT_OPS", "1")
        .args([&format!("tests/adv/{file}.ndjson"), "4"])
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&output.stdout);
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(i32::from(!accepted)), "{file} {out}{err}");
    if !accepted {
        // A type error inside the generated prelude would invalidate the test.
        assert!(out.contains("rejected: Nat.probe:"), "{file} {out}{err}");
    }
    let report = err.lines().find(|line| line.starts_with("native Nat ")).unwrap();
    assert_eq!(report.split_once(": ").unwrap().1, native, "{file} {err}");
}

#[test]
fn equations_on_fresh_variables() {
    check("good_natop_valid_beta_renamed", true, "ble beq add sub div mod xor");
    check("good_natop_real_mul", true, "add mul");
    check("good_nat_shift_mask", true, "ble beq add sub div mod land shiftRight");
    check("bad_natop_partial_sub", false, "ble beq add");
    for name in ["changed_fuel", "false_guard", "swapped_branch"] {
        check(&format!("bad_natop_{name}"), false, "ble beq add sub");
    }
    check("bad_natop_wrong_bool_cell", false, "ble beq add sub div mod");
}
