//! A Nat operation the kernel computes natively is checked against its own
//! definition (src/kernel/tc/natdef.rs). The vectors are
//! tests/adv/{good,bad}_natdef_*.ndjson, written by
//! scripts/vectors_natdef.py: each bad one defines an operation whose body
//! computes something else and ends in a proof of `∀ (p : Prop), p` with no
//! axiom, which holds if the kernel computes the operation natively without
//! looking at the body.

use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_gruszka");

fn vector(name: &str) -> String {
    format!("{}/tests/adv/{name}.ndjson", env!("CARGO_MANIFEST_DIR"))
}

/// Exit status and the last line of stdout.
fn check(args: &[&str]) -> (i32, String) {
    let o = Command::new(BIN).args(args).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    (o.status.code().unwrap_or(-1), out.lines().last().unwrap_or("").to_string())
}

/// Each forged definition is rejected at the operation's own declaration,
/// with the equation that failed, whatever the number of workers.
#[test]
fn a_definition_that_disagrees_with_the_native_arithmetic_is_rejected() {
    let cases = [
        ("add_forged", "add", "add x (succ y) = succ (add x y) does not hold by definition"),
        ("add_wrong_step", "add", "add x (succ y) = succ (add x y) does not hold by definition"),
        ("sub_forged", "sub", "sub x (succ y) = Nat.pred (sub x y) does not hold by definition"),
        ("sub_forged_pred", "sub", "Nat.pred (succ x) = x does not hold by definition"),
        ("sub_no_pred", "sub", "Nat.pred is not declared before it"),
        ("mul_forged", "mul", "mul x 0 = 0 does not hold by definition"),
        ("mul_levelled_add", "mul", "Nat.add is not declared before it as the built-in operation"),
        ("mul_before_add", "mul", "Nat.add is not declared before it as the built-in operation"),
        ("pow_forged", "pow", "pow x 0 = 1 does not hold by definition"),
        ("shiftLeft_forged", "shiftLeft", "shiftLeft x (succ y) = shiftLeft (Nat.mul 2 x) y does not hold by definition"),
        ("shiftRight_forged", "shiftRight", "shiftRight x (succ y) = Nat.div (shiftRight x y) 2 does not hold by definition"),
        ("div_forged", "div", "div x y does not come to a test of Nat.ble 1 y"),
        ("div_forged_go", "div", "Nat.div.go y hy (succ fuel) x h does not come to a test of Nat.ble y x"),
        ("div_go_no_count", "div", "Nat.div.go y hy (succ fuel) x h = succ (go y hy fuel (Nat.sub x y) _) when Nat.ble y x = true does not hold by definition"),
        ("div_no_go", "div", "its recursion is expected through Nat.div.go, and Nat.div.go is not declared before it"),
        ("mod_forged", "mod", "mod (succ x) y does not come to tests of Nat.ble y (succ x) and Nat.ble 1 y"),
        ("mod_forged_go", "mod", "Nat.modCore.go y hy (succ fuel) x h does not come to a test of Nat.ble y x"),
        ("mod_no_zero_divisor", "mod", "mod (succ x) y does not come to tests of Nat.ble y (succ x) and Nat.ble 1 y"),
        ("beq_forged", "beq", "beq 0 (succ x) = false does not hold by definition"),
        ("beq_is_ble", "beq", "beq 0 (succ x) = false does not hold by definition"),
        ("ble_forged", "ble", "ble (succ x) 0 = false does not hold by definition"),
        ("ble_is_beq", "ble", "ble 0 (succ x) = true does not hold by definition"),
    ];
    for (name, op, why) in cases {
        for workers in ["1", "4"] {
            let (rc, line) = check(&[&vector(&format!("bad_natdef_{name}")), workers]);
            let want = format!("rejected: Nat.{op}: the kernel computes Nat.{op} natively and its definition does not agree: ");
            assert_eq!(rc, 1, "{name} at {workers} workers: {line}");
            assert!(line.starts_with(&want) && line.ends_with(why), "{name} at {workers} workers: {line}");
        }
    }
}

/// Honest definitions pass, and the theorems after them that need the
/// native arithmetic or the unfolded bodies still check.
#[test]
fn definitions_that_agree_are_accepted() {
    for name in ["add", "sub", "mul", "pow", "shiftLeft", "shiftRight", "div", "mod", "beq", "ble", "all"] {
        for workers in ["1", "4"] {
            let (rc, line) = check(&[&vector(&format!("good_natdef_{name}")), workers]);
            assert_eq!((rc, line.as_str()), (0, "accepted"), "{name} at {workers} workers");
        }
    }
}

/// Kompot: a checked operation's declaration is marked recheck, so neither
/// the trace nor the static key carries it and `--drink` checks it again.
#[test]
fn a_checked_operation_is_never_carried() {
    let tmp = |n: &str| {
        std::env::temp_dir().join(format!("gruszka-natdef-{}-{n}", std::process::id())).to_string_lossy().into_owned()
    };
    let (s, _) = susz::pack::pack_to_vec(&vector("good_natdef_all"), &susz::pack::Options { threads: 1 }).unwrap();
    let (sp, k, k2) = (tmp("x.susz"), tmp("x.kompot"), tmp("x2.kompot"));
    std::fs::write(&sp, &s).unwrap();
    let (rc, line) = check(&["--brew", &k, &sp, "1"]);
    assert_eq!((rc, line.as_str()), (0, "accepted"));
    let kk = susz::kompot::Kompot::read(&std::fs::read(&k).unwrap()).unwrap();
    // add, sub, mul, pow, shiftLeft, shiftRight, div, mod, beq, ble
    // (Nat.pred and the helpers of div and mod are no built-ins)
    let rechecked = kk.traces.iter().filter(|t| t.recheck).count();
    assert_eq!(rechecked, 10);
    let (kc, sum) = susz::carry::carry(&s, &kk, &s, 1).unwrap();
    assert!(sum.carried > 0);
    let mut to_check = 0;
    for (t, o) in kk.traces.iter().zip(&kc.outcomes) {
        if t.recheck {
            assert_eq!(*o, susz::kompot::Outcome::ToCheck);
        }
        to_check += (*o == susz::kompot::Outcome::ToCheck) as u64;
    }
    assert!(to_check >= 10 && to_check + sum.carried == sum.decls);
    std::fs::write(&k2, kc.to_bytes()).unwrap();
    let (rc, line) = check(&["--drink", &k2, "--kompot-sample", "0", &sp, "1"]);
    assert_eq!(rc, 0, "{line}");
    assert!(line.starts_with(&format!("accepted ({to_check} checked, {} carried from ", sum.carried)), "{line}");
    for f in [&sp, &k, &k2] {
        let _ = std::fs::remove_file(f);
    }
}
