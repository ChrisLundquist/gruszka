//! Check the entire NDJSON -> Susz -> kernel path. In a two-argument
//! selector, truncating a large index to zero or one gives a valid term.

use std::io::Write;
use std::process::Command;

const SELECTOR: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"select"}}
{"ie":0,"sort":0}
{"ie":1,"forallE":{"name":0,"type":0,"body":0,"binderInfo":"default"}}
{"ie":2,"forallE":{"name":0,"type":0,"body":1,"binderInfo":"default"}}
{"ie":3,"bvar":INDEX}
{"ie":4,"lam":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":0,"type":0,"body":4,"binderInfo":"default"}}
{"def":{"name":1,"type":2,"value":5,"levelParams":[],"all":[1],"hints":"opaque","safety":"safe"}}
"#;

#[test]
fn large_indices_never_alias_either_bound_variable() {
    let path = std::env::temp_dir().join(format!("gruszka-index-{}.ndjson", std::process::id()));
    let check = |index: u128| {
        std::fs::File::create_new(&path)
            .unwrap()
            .write_all(SELECTOR.replace("INDEX", &index.to_string()).as_bytes())
            .unwrap();
        let run = Command::new(env!("CARGO_BIN_EXE_gruszka"))
            .arg(&path)
            .arg("1")
            .output();
        std::fs::remove_file(&path).unwrap();
        let run = run.unwrap();
        let stdout = String::from_utf8(run.stdout).unwrap();
        let ok = match (index, run.status.code()) {
            (0 | 1, Some(0)) => stdout == "accepted\n",
            (2, Some(1)) => stdout.starts_with("rejected: select: value has loose bound variables"),
            (3.., Some(1)) => stdout.starts_with("rejected:"),
            (3.., Some(2)) => {
                stdout.starts_with("declined: a term has ")
                    || stdout.starts_with("declined: cannot pack:")
            }
            _ => false,
        };
        assert!(ok, "index {index}, status {}, {stdout}", run.status);
    };

    for index in [0, 1, 2] {
        check(index);
    }
    for bits in [16, 32, 64] {
        let boundary = 1u128 << bits;
        for index in [boundary - 2, boundary - 1, boundary, boundary + 1] {
            check(index);
        }
    }
}
