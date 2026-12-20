//! The scheduler may check a later ill-typed proof first. The reported
//! failure must still be the first one in file order.
use std::io::Write;
use std::process::Command;

#[test]
fn failures_with_shared_binder_domains_follow_file_order() {
    let path = std::env::temp_dir().join(format!("gruszka-order-{}.ndjson", std::process::id()));
    let mut out = std::fs::File::create_new(&path).unwrap();
    out.write_all(br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"B"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
{"ie":2,"const":{"name":2,"us":[]}}
{"ie":3,"bvar":0}
{"ie":4,"forallE":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":5,"lam":{"name":0,"type":1,"body":3,"binderInfo":"default"}}
{"ie":6,"forallE":{"name":0,"type":2,"body":2,"binderInfo":"default"}}
{"ie":7,"lam":{"name":0,"type":2,"body":3,"binderInfo":"default"}}
"#).unwrap();
    // Alternate A → A and B → B. At 31 and 72, give the other
    // identity as the proof. Both groups cross a batch boundary.
    for i in 0..80 {
        let id = i + 3;
        let ty = if i % 2 == 0 { 4 } else { 6 };
        let proof = match i { 31 => 5, 72 => 7, _ => ty + 1 };
        writeln!(out, r#"{{"in":{id},"str":{{"pre":0,"str":"d{i}"}}}}"#).unwrap();
        writeln!(out, r#"{{"thm":{{"all":[{id}],"levelParams":[],"name":{id},"type":{ty},"value":{proof}}}}}"#).unwrap();
    }
    drop(out);
    for order in ["ns", "file"] {
        for workers in [1, 4] {
            let run = Command::new(env!("CARGO_BIN_EXE_gruszka"))
                .arg(&path)
                .arg(workers.to_string())
                .env("SK_ORDER", order)
                .output()
                .unwrap();
            let verdict = String::from_utf8_lossy(&run.stdout);
            assert_eq!(run.status.code(), Some(1), "{order} {workers}: {verdict}");
            assert!(verdict.starts_with("rejected: d31:"), "{order} {workers}: {verdict}");
        }
    }
    std::fs::remove_file(path).unwrap();
}
