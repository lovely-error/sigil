use std::path::{Path, PathBuf};

fn check_with_big_stack(src: &str) -> Result<sigil_neo::check::Checker, String> {
    const STACK: usize = 64 * 1024 * 1024;
    let owned = src.to_string();
    std::thread::Builder::new()
        .name("sigil-example-test".to_string())
        .stack_size(STACK)
        .spawn(move || sigil_neo::check::check_program(&owned))
        .expect("spawn test checker thread")
        .join()
        .expect("checker worker panicked")
}

fn example_files() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("read examples/ directory")
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            if path.extension().and_then(|s| s.to_str()) == Some("sig") {
                Some(path)
            } else {
                None
            }
        })
        .collect();
    files.sort();
    assert!(!files.is_empty(), "expected .sig files in examples/");
    files
}

#[test]
fn consistency_gate_fail_hurkens_star() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("fail_hurkens_star.sig");
    let src = std::fs::read_to_string(&path).expect("read fail_hurkens_star.sig");
    if let Ok(checker) = check_with_big_stack(&src) {
        assert!(
            checker.has_errors(),
            "CONSISTENCY BROKEN: examples/fail_hurkens_star.sig checked without error!\n{}",
            checker.report()
        );
    }
}

#[test]
fn all_examples_match_expected_outcome() {
    let mut failures = Vec::new();
    for path in example_files() {
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .expect("utf-8 filename");
        let expect_fail = name.starts_with("fail_");
        let src =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("failed to read {name}: {e}"));
        match check_with_big_stack(&src) {
            Ok(checker) => {
                if expect_fail && !checker.has_errors() {
                    failures.push(format!(
                        "{name}: expected failure, but checked cleanly:\n{}",
                        checker.report()
                    ));
                } else if !expect_fail && checker.has_errors() {
                    failures.push(format!(
                        "{name}: expected success, but failed:\n{}",
                        checker.report()
                    ));
                }
            }
            Err(err) => {
                if !expect_fail {
                    failures.push(format!(
                        "{name}: expected success, got parse/check error: {err}"
                    ));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "example suite failures ({}):\n{}",
        failures.len(),
        failures.join("\n---\n")
    );
}
