//! A session may check a declaration after a later one only when the
//! earlier one cannot reach a constant declared after it. Each file here
//! is ordered so that one worker checks `b` after later declarations, in
//! the session that checked them.
use std::process::Command;

const HEAD: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"B"}}
{"in":3,"str":{"pre":0,"str":"a1"}}
{"in":4,"str":{"pre":0,"str":"b"}}
{"in":5,"str":{"pre":0,"str":"late"}}
{"in":6,"str":{"pre":0,"str":"later"}}
{"in":7,"str":{"pre":0,"str":"NAME7"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"const":{"name":2,"us":[]}}
{"ie":3,"bvar":0}
{"ie":4,"forallE":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":5,"forallE":{"name":0,"type":2,"body":2,"binderInfo":"default"}}
{"ie":6,"lam":{"name":0,"type":1,"body":3,"binderInfo":"default"}}
{"ie":7,"bvar":1}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":4,"value":6}}
"#;

// `fun (h : B) => (fun (_ : A → A) => h) c`, a proof of `B → B` that
// names constant `c` (expression 8) without depending on what it is.
const USES: &str = r#"{"ie":9,"lam":{"name":0,"type":4,"body":7,"binderInfo":"default"}}
{"ie":10,"app":{"fn":9,"arg":8}}
{"ie":11,"lam":{"name":0,"type":2,"body":10,"binderInfo":"default"}}
"#;
const B: &str = r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":5,"value":11}}
"#;
const LATE: &str = r#"{"thm":{"all":[5],"levelParams":[],"name":5,"type":4,"value":6}}
"#;
// `later : A → B → B := fun (_ : A) => <b's proof>`: its type starts with
// A, so it is ordered with `a1`, before `b`, and its check leaves the
// type of b's proof in the session.
const LATER_SHARES_PROOF: &str = r#"{"ie":12,"forallE":{"name":0,"type":1,"body":5,"binderInfo":"default"}}
{"ie":13,"lam":{"name":0,"type":1,"body":11,"binderInfo":"default"}}
{"thm":{"all":[6],"levelParams":[],"name":6,"type":12,"value":13}}
"#;
const LATER_PLAIN: &str = r#"{"thm":{"all":[6],"levelParams":[],"name":6,"type":4,"value":6}}
"#;

struct Run {
    code: Option<i32>,
    verdict: String,
    stats: String,
}

fn run(name: &str, text: &str, workers: u32, back: bool) -> Run {
    let path = std::env::temp_dir().join(format!("gruszka-back-{}-{name}.ndjson", std::process::id()));
    std::fs::write(&path, text).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_gruszka"))
        .arg(&path)
        .arg(workers.to_string())
        .env("SK_SESS_STATS", "1")
        .env("SK_BACK", if back { "1" } else { "0" })
        .output()
        .unwrap();
    std::fs::remove_file(&path).unwrap();
    Run {
        code: out.status.code(),
        verdict: String::from_utf8_lossy(&out.stdout).lines().last().unwrap_or("").to_string(),
        stats: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// The count on the SESS line that starts with `label`.
fn stat(r: &Run, label: &str) -> u64 {
    let line = r.stats.lines().find(|l| l.starts_with(label)).unwrap_or_else(|| panic!("no '{label}' in {}", r.stats));
    line[label.len()..].split(|c: char| !c.is_ascii_digit()).find(|s| !s.is_empty()).unwrap().parse().unwrap()
}

const STEPPED: &str = "SESS checked after a later declaration: ";
const QUALIFY: &str = "SESS declarations a session may step back to: ";

/// The same exit code and last line with and without kept sessions, at
/// one and four workers, and the line holds `reason`. Returns the
/// one-worker run with kept sessions.
fn same_as_before(name: &str, text: &str, code: i32, reason: &str) -> Run {
    let old = run(name, text, 1, false);
    assert_eq!(old.code, Some(code), "{name}: {}", old.verdict);
    assert!(old.verdict.contains(reason), "{name}: {}", old.verdict);
    for workers in [1, 4] {
        for back in [true, false] {
            let r = run(name, text, workers, back);
            assert_eq!((r.code, &r.verdict), (old.code, &old.verdict), "{name} workers {workers} back {back}\n{}", r.stats);
        }
    }
    run(name, text, 1, true)
}

#[test]
fn a_valid_earlier_declaration_joins_the_session() {
    // `late` is declared before `b`, which names it. `later` shares b's
    // proof term and is checked first.
    let c = r#"{"ie":8,"const":{"name":5,"us":[]}}
"#;
    let text = [HEAD, LATE, c, USES, B, LATER_SHARES_PROOF].concat();
    let r = same_as_before("valid", &text, 0, "accepted");
    assert!(stat(&r, STEPPED) >= 1, "b was not checked in the later declarations' session\n{}", r.stats);
}

#[test]
fn a_later_constant_in_main_is_not_masked_by_the_session() {
    // `b` names `late`, declared after it. `later` holds b's whole proof
    // and is valid, so the session knows the proof's type when `b` comes.
    // The expression naming `late` precedes its declaration: no
    // declaration of the file may join a session backward.
    let c = r#"{"ie":8,"const":{"name":5,"us":[]}}
"#;
    let text = [HEAD, c, USES, B, LATE, LATER_SHARES_PROOF].concat();
    let r = same_as_before("main", &text, 2, "declined: b: reduction reached constant late that is not declared before");
    assert_eq!(stat(&r, QUALIFY), 0, "{}", r.stats);
    assert_eq!(stat(&r, STEPPED), 0, "{}", r.stats);
}

#[test]
fn a_later_constant_in_a_proof_block_sends_the_theorem_to_a_new_session() {
    // As above, but nothing else uses b's proof, so the packer keeps it
    // in b's block and MAIN never names `late` early. The reader refuses
    // the block; the session that tried it is not the one that reports.
    let c = r#"{"ie":8,"const":{"name":5,"us":[]}}
"#;
    let text = [HEAD, c, USES, B, LATE, LATER_PLAIN].concat();
    let r = same_as_before("block", &text, 1, "late is not declared before the theorem");
    assert_eq!(stat(&r, STEPPED), 0, "{}", r.stats);
}

#[test]
fn a_declaration_that_names_itself_gets_its_own_session() {
    let c = r#"{"ie":8,"const":{"name":4,"us":[]}}
"#;
    let text = [HEAD, c, USES, B, LATE, LATER_PLAIN].concat();
    let r = same_as_before("self", &text, 1, "b is not declared before the theorem");
    assert_eq!(stat(&r, STEPPED), 0, "{}", r.stats);
}

#[test]
fn a_built_in_name_declared_later_keeps_the_old_rule() {
    // `b` is valid and precedes a declaration under a name the kernel
    // looks up by itself. A session that saw the name declared must not
    // check `b`. Under any other name the step is taken.
    let c = r#"{"ie":8,"const":{"name":3,"us":[]}}
"#;
    let named = |n: &str| {
        let axiom = r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":0}}
"#;
        [HEAD, c, USES, B, axiom, LATER_PLAIN].concat().replace("NAME7", n)
    };
    let r = same_as_before("builtin", &named("outParam"), 0, "accepted");
    assert_eq!(stat(&r, STEPPED), 0, "{}", r.stats);
    let r = same_as_before("plain", &named("other"), 0, "accepted");
    assert!(stat(&r, STEPPED) >= 1, "{}", r.stats);
}
