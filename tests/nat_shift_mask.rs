//! `(x >>> k) &&& mask` on literals is read in place when the shifted copy
//! would be past one word (`land_of_shift`). The checker's answers against
//! num-bigint's, on theorems `Q (land (shiftRight x k) mask) → Q v`.
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::io::Write;
use std::process::Command;

/// The verdict on one theorem per case `(x, k, mask, mask first, v)`.
fn run(name: &str, workers: &str, cases: &[(BigUint, BigUint, BigUint, bool, BigUint)]) -> (Option<i32>, String) {
    let path = std::env::temp_dir().join(format!("gruszka-{name}-{}.ndjson", std::process::id()));
    let mut out = std::io::BufWriter::new(std::fs::File::create_new(&path).unwrap());
    // Nat, the two operations and Q, from the adversarial vector
    let base = include_str!("adv/good_nat_shift_mask.ndjson");
    let mut ids = (0u64, 0u64);
    let mut op = [0u64; 3];
    for l in base.lines().take_while(|l| !l.contains("\"table\"")) {
        writeln!(out, "{l}").unwrap();
        let v: Vec<&str> = l.split(|c: char| !c.is_ascii_alphanumeric()).filter(|s| !s.is_empty()).collect();
        let at = |key: &str| v.iter().position(|s| *s == key).map(|i| v[i + 1].parse::<u64>().unwrap());
        if let Some(i) = at("in") {
            ids.0 = ids.0.max(i);
            for (o, nm) in op.iter_mut().zip(["shiftRight", "land", "Q"]) {
                if v.last() == Some(&nm) {
                    *o = i;
                }
            }
        }
        if let Some(i) = at("ie") {
            ids.1 = ids.1.max(i);
        }
    }
    assert!(op.iter().all(|&i| i != 0));
    let (mut name_id, mut e) = ids;
    let mut ex = |out: &mut dyn Write, s: String| {
        e += 1;
        writeln!(out, "{{\"ie\":{e},{s}}}").unwrap();
        e
    };
    let [shr, land, q] = op.map(|i| ex(&mut out, format!("\"const\":{{\"name\":{i},\"us\":[]}}")));
    let var = ex(&mut out, "\"bvar\":0".into());
    for (i, (x, k, m, first, v)) in cases.iter().enumerate() {
        let [x, k, m, v] = [x, k, m, v].map(|n| ex(&mut out, format!("\"natVal\":\"{n}\"")));
        let mut app = |f, a| ex(&mut out, format!("\"app\":{{\"fn\":{f},\"arg\":{a}}}"));
        let s = app(shr, x);
        let s = app(s, k);
        let (a, b) = if *first { (m, s) } else { (s, m) };
        let t = app(land, a);
        let t = app(t, b);
        let (l, r) = (app(q, t), app(q, v));
        let ty = ex(&mut out, format!("\"forallE\":{{\"name\":0,\"type\":{l},\"body\":{r},\"binderInfo\":\"default\"}}"));
        let val = ex(&mut out, format!("\"lam\":{{\"name\":0,\"type\":{l},\"body\":{var},\"binderInfo\":\"default\"}}"));
        name_id += 1;
        writeln!(out, "{{\"in\":{name_id},\"str\":{{\"pre\":0,\"str\":\"case{i}\"}}}}").unwrap();
        writeln!(out, "{{\"thm\":{{\"all\":[{name_id}],\"levelParams\":[],\"name\":{name_id},\"type\":{ty},\"value\":{val}}}}}").unwrap();
    }
    out.flush().unwrap();
    let r = Command::new(env!("CARGO_BIN_EXE_gruszka")).arg(&path).arg(workers).output().unwrap();
    std::fs::remove_file(path).unwrap();
    (r.status.code(), String::from_utf8_lossy(&r.stdout).into_owned())
}

#[test]
fn shifted_words_match_the_library() {
    let mut seed = 0x5817_f7ed_3a5c_0002u64;
    let mut rnd = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut cases = Vec::new();
    for i in 0..3000 {
        let digits = 1 + rnd() % if i % 8 == 0 { 150 } else { 12 };
        let x = BigUint::from_bytes_le(&(0..digits).flat_map(|_| (if rnd() % 4 == 0 { 0 } else { rnd() }).to_le_bytes()).collect::<Vec<_>>());
        let mut k = BigUint::from(match rnd() % 4 {
            0 => 64 * (rnd() % (digits + 1)),
            1 => (x.bits() + 2).saturating_sub(rnd() % 70),
            _ => rnd() % (64 * digits + 70),
        });
        if rnd() % 32 == 0 {
            k += BigUint::one() << 64usize;
        }
        let m = match rnd() % 8 {
            0 => BigUint::zero(),
            1 => (BigUint::from(rnd()) << 64usize) + rnd(),
            2 => BigUint::from(u64::MAX),
            _ => BigUint::from(rnd() >> (rnd() % 64)),
        };
        let v = u64::try_from(&k).map_or(BigUint::zero(), |k| (&x >> k as usize) & &m);
        cases.push((x, k, m, rnd() % 2 == 0, v));
    }
    for workers in ["1", "4"] {
        let (code, out) = run(&format!("shift-good-{workers}"), workers, &cases);
        assert_eq!((code, out.trim()), (Some(0), "accepted"), "{workers} workers");
    }
    // one wrong bit, inside the mask or just past it, in one theorem
    for _ in 0..40 {
        let i = (rnd() % cases.len() as u64) as usize;
        let mut wrong = cases[i..(i + 3).min(cases.len())].to_vec();
        wrong[0].4 ^= BigUint::one() << (rnd() % 66) as usize;
        let (code, out) = run("shift-bad", "1", &wrong);
        assert_eq!(code, Some(1), "case {i}: {out}");
        assert!(out.starts_with("rejected: case0:"), "case {i}: {out}");
    }
}
