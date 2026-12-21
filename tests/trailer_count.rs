//! The loader sizes MAIN from the trailer's expression count. A file whose
//! trailer counts fewer expressions than MAIN defines must get a verdict,
//! never a panic, whichever expression first passes the count.
use std::process::Command;

#[test]
fn an_understated_expression_count_is_never_accepted_and_never_panics() {
    let src = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/adv/good_lambda_opened_again.ndjson");
    let (packed, _) = susz::pack::pack_to_vec(src, &susz::pack::Options { threads: 1 }).ok().unwrap();
    // trailer: four u32 counts (names, levels, expressions, declarations),
    // then the directory; its length sits before the end magic
    let len = packed.len();
    let tl = u32::from_le_bytes(packed[len - 8..len - 4].try_into().unwrap()) as usize;
    let at = len - tl + 8;
    let exprs = u32::from_le_bytes(packed[at..at + 4].try_into().unwrap());
    assert!(exprs > 4, "the fixture should define several expressions");
    let dir = std::env::temp_dir().join(format!("gruszka-trailer-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let file = dir.join("count.susz");
    let mut seen_reject = false;
    for count in 0..exprs {
        let mut bytes = packed.clone();
        bytes[at..at + 4].copy_from_slice(&count.to_le_bytes());
        std::fs::write(&file, &bytes).unwrap();
        for args in [&["1"][..], &["4"], &["1", "--only", "t"]] {
            let run = Command::new(env!("CARGO_BIN_EXE_gruszka")).arg(&file).args(args).output().unwrap();
            let out = String::from_utf8_lossy(&run.stdout);
            let last = out.lines().last().unwrap_or("");
            let code = run.status.code();
            assert!(
                (code == Some(1) && last.starts_with("rejected:")) || (code == Some(2) && last.starts_with("declined:")),
                "count {count} of {exprs}, {args:?}: {code:?} {out} {}",
                String::from_utf8_lossy(&run.stderr)
            );
            seen_reject |= code == Some(1);
        }
    }
    // the true count still passes
    std::fs::write(&file, &packed).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_gruszka")).arg(&file).arg("1").output().unwrap();
    assert!(run.status.success() && run.stdout.ends_with(b"accepted\n"), "{:?}", run.stdout);
    assert!(seen_reject, "a full read reports the wrong count as a rejection");
    std::fs::remove_dir_all(&dir).unwrap();
}
