//! Distinct raw ids can denote the same universe parameter.
use std::io::Write;
use std::process::Command;
use susz::pack::{Decl, Head, Options, Packer};

fn check(bytes: &[u8], target: &str, duplicate: bool) {
    let path = std::env::temp_dir().join(format!("gruszka-params-{target}-{}.susz", std::process::id()));
    std::fs::File::create_new(&path).unwrap().write_all(bytes).unwrap();
    for subset in [false, true] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_gruszka"));
        if subset {
            cmd.args(["--only", target]);
        }
        let result = cmd.arg(&path).arg("4").output().unwrap();
        let out = String::from_utf8(result.stdout).unwrap();
        assert_eq!(result.status.code(), Some(i32::from(duplicate)), "{out}");
        if duplicate {
            assert!(out.contains("universe parameters named twice"), "{out}");
        }
    }
    std::fs::remove_file(&path).unwrap();
}

#[test]
fn aliases_in_an_earlier_parameter_list_still_count_as_duplicates() {
    for (last, duplicate) in [(2, false), (3, true)] {
        let mut p = Packer::new();
        p.meta(r#"{"exporter":{"name":"test","version":"0"},"format":{"version":"3.1.0"}}"#).unwrap();
        for (id, name) in [(1, "u"), (2, "v"), (3, "u"), (4, "first"), (5, "target")] {
            p.name_str(id, 0, name).unwrap();
        }
        p.sort(0, 0).unwrap();
        for (name, level_params) in [(4, vec![1, last]), (5, vec![1])] {
            p.decl(&Decl::Axiom { head: Head { name, level_params, ty: 0 }, is_unsafe: false }).unwrap();
        }
        let (bytes, _) = p.to_vec(&Options { threads: 1 }).unwrap();
        check(&bytes, "target", duplicate);
    }
}

#[test]
fn a_later_clean_head_does_not_clear_a_constructor_duplicate() {
    let fixture = include_str!("adv/good_renov_014_SBool.ndjson");
    // Give just SBool.t two ids for the same name. SBool.f and the
    // recursor still have empty parameter lists.
    let data = fixture
        .replace(r#"{"inductive":"#, r#"{"in":8,"str":{"pre":0,"str":"SBool"}}
{"inductive":"#)
        .replace(r#""levelParams":[],"name":2"#, r#""levelParams":[1,8],"name":2"#);
    let path = std::env::temp_dir().join(format!("gruszka-heads-{}.ndjson", std::process::id()));
    std::fs::File::create_new(&path).unwrap().write_all(data.as_bytes()).unwrap();
    let (bytes, _) = susz::pack::pack_to_vec(path.to_str().unwrap(), &Options { threads: 1 }).unwrap();
    std::fs::remove_file(&path).unwrap();
    check(&bytes, "SBool", true);
}
