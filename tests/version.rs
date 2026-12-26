//! `--version` prints the version, but only as the one argument: beside a
//! file, exit status 0 would read as "accepted".
use std::process::{Command, Output};

fn gruszka(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_gruszka")).args(args).output().unwrap()
}

#[test]
fn version_is_printed_only_alone() {
    for flag in ["--version", "-V"] {
        let run = gruszka(&[flag]);
        assert_eq!(run.status.code(), Some(0));
        assert_eq!(run.stdout, concat!("gruszka ", env!("CARGO_PKG_VERSION"), "\n").as_bytes());
        for args in [[flag, "1"], [flag, "no-such-file.susz"], ["no-such-file.susz", flag]] {
            assert_eq!(gruszka(&args).status.code(), Some(2), "{args:?}");
        }
    }
}
