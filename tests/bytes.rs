//! An answer alone cannot distinguish native evaluation from ordinary unfolding.
use std::process::Command;

fn check(name: &str, accepted: bool, size: bool, get: bool) {
    let kind = if accepted { "good" } else { "bad" };
    let path = format!("tests/adv/{kind}_bytes_{name}.ndjson");
    let result = Command::new(env!("CARGO_BIN_EXE_gruszka"))
        .env("GRUSZKA_NAT_OPS", "1")
        .args([&path, "4"])
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&result.stdout);
    let err = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(i32::from(!accepted)), "{path} {out}{err}");
    if !accepted {
        // Do not count a malformed prelude as a successful negative test.
        assert!(out.contains("rejected: byteProbe:"), "{path} {out}{err}");
    }
    assert_eq!(err.contains("ByteArray.size native"), size, "{path} {err}");
    assert_eq!(err.contains("ByteArray.getAsNat! native"), get, "{path} {err}");
}

#[test]
fn equations_and_fallback() {
    for case in ["native", "proof", "huge", "string_only"] {
        check(case, true, true, true);
    }
    for accepted in [true, false] {
        check("size", accepted, false, true);
        for case in ["get", "oob", "one", "of_nat"] {
            check(case, accepted, true, false);
        }
        check("disagree", accepted, false, false);
    }
}

#[test]
fn literal_meaning() {
    check("utf8", true, false, false);
    for case in [
        "array_extra",
        "array_changed",
        "byte_extra",
        "byte_changed",
        "nil_false",
        "of_nat_type",
        "invalid_utf8",
        "confusion",
        "late_of_list",
    ] {
        check(case, false, false, false);
    }
}

#[test]
fn indexed_proof_blocks_and_late_conversion() {
    let path = std::env::temp_dir().join(format!("gruszka-byte-block-{}.susz", std::process::id()));
    for (case, status) in [
        ("good_bytes_proof", 0),
        ("bad_bytes_one", 1),
        ("bad_bytes_late_of_list", 1),
    ] {
        let (bytes, _) =
            susz::pack::pack_to_vec(&format!("tests/adv/{case}.ndjson"), &susz::pack::Options { threads: 1 }).unwrap();
        std::fs::write(&path, bytes).unwrap();
        for workers in ["1", "4"] {
            let result = Command::new(env!("CARGO_BIN_EXE_gruszka"))
                .args(["--only", "byteProbe"])
                .arg(&path)
                .arg(workers)
                .output()
                .unwrap();
            let out = String::from_utf8_lossy(&result.stdout);
            assert_eq!(result.status.code(), Some(status), "{case} {out}");
            let prefix = if status == 0 {
                "checked: byteProbe"
            } else {
                "rejected: byteProbe:"
            };
            assert!(out.contains(prefix), "{case} {out}");
        }
    }
    std::fs::remove_file(path).unwrap();
}
