//! Semantic admission of the kernel's literal arithmetic shortcuts.
//! The candidate shortcut is disabled. Its body runs on fresh variables,
//! with only the rules proved earlier in this file. Failure at any point
//! leaves an ordinary definition for the usual declaration checks.

use super::*;
use std::time::Instant;

pub(crate) fn validate_nat_ops(
    env: &'static Env<'static>,
    shared: &'static Shared,
    first_fail: &'static AtomicU32,
    stack: usize,
    stack_limit: usize,
    producer: Option<susz::kompot::Producer>,
) {
    let report = std::env::var_os("GRUSZKA_NAT_OPS").is_some();
    let start = Instant::now();
    if !env.nat_candidates.is_empty() {
        std::thread::Builder::new()
            .stack_size(stack)
            .spawn(move || {
                // Borrow the unused overflow arenas. No validation value or
                // session table survives into a worker checking declarations.
                let mut big = super::super::env::region().big.lock().unwrap();
                let mut w = Worker::new_in(env, shared, first_fail, stack_limit, KOMPOT, big.take().unwrap());
                let src = super::super::EnvSource { env };
                let keys = producer.as_ref().map(|p| susz::allow::Allow::new(&src, p));
                for &(row, op) in &env.nat_candidates {
                    w.sess_end = true;
                    w.kompot_begin(env.consts.decl(row), None);
                    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        // Earlier declarations have not been checked yet. A
                        // malformed helper can diverge. Use the same budget
                        // as other speculative rule derivations, and never
                        // install a rule for an incomplete derivation.
                        let budget = if op == BYTE_GET as usize - 1 { 1 << 20 } else { rules::BUDGET };
                        w.attempt(Att::Derive, budget, |w| {
                            w.check_decl(env.consts.decl(row))?;
                            if op < NAT_OPS.len() {
                                w.validate_op(row, op)
                            } else {
                                w.validate_bytes(row, (op + 1) as u8)
                            }
                        })
                    }));
                    let ok = matches!(result, Ok(Ok(Some(()))));
                    let mut trace = w.tr.take();
                    if let Some(keys) = &keys {
                        trace.recheck |= !covered_by_key(env, keys, row, &trace);
                    }
                    env.finish_nat_op(row, op, ok, trace);
                    if report && op >= NAT_OPS.len() {
                        let name = BYTE_OPS[op - NAT_OPS.len()];
                        if ok {
                            eprintln!("ByteArray.{name} native");
                        } else {
                            eprintln!("ByteArray.{name} unfolded ({result:?})");
                        }
                    }
                    if !ok {
                        if report && op < NAT_OPS.len() {
                            eprintln!("Nat.{} unfolded ({result:?})", NAT_OPS[op]);
                        }
                        w.after_panic();
                    }
                }
                w.blk.clear();
                w.stash.blk.clear();
                *big = Some((w.blk, w.stash.blk));
            })
            .unwrap()
            .join()
            .unwrap();
    }
    if report {
        let names: Vec<_> = env
            .nat_candidates
            .iter()
            .filter(|&&(r, _)| env.native_enabled(r))
            .map(|&(_, i)| NAT_OPS[i])
            .collect();
        eprintln!(
            "native Nat {}/{} in {:.3} ms: {}",
            names.len(),
            NAT_OPS.len(),
            start.elapsed().as_secs_f64() * 1000.0,
            names.join(" ")
        );
    }
}

/// A custom implementation may omit a prerequisite from its syntax
/// (e.g. inline add). In that case the static fallback cannot cover all
/// validation reads, so consumers must be rechecked even on a key match.
pub(crate) fn covered_by_key(env: &Env, keys: &susz::allow::Allow, row: u32, trace: &Trace) -> bool {
    if trace.uncarryable || !trace.absent.is_empty() {
        return false;
    }
    let key = susz::kompot::Trace {
        untraced: true,
        ..Default::default()
    };
    let Ok(set) = keys.reads(env.consts.decl(row), &key) else {
        return false;
    };
    trace.reads.iter().all(|&read| {
        // All rows of a block share a signature.
        let part = if read & 3 == P_SIG as u64 {
            let d = env.consts.decl((read >> 2) as u32);
            (env.decl_rows[d as usize].0 as u64) << 2
        } else {
            read
        };
        set.binary_search(&part).is_ok()
    })
}

macro_rules! require {
    ($cond:expr) => {
        if !$cond {
            if std::env::var_os("GRUSZKA_NAT_OPS").is_some() {
                eprintln!("equation failed at {}: {}", line!(), stringify!($cond));
            }
            return Err(Stop::Reject);
        }
    };
}

impl Worker {
    /// A *previously admitted* binary operation, including its type.
    fn nat_bin(&mut self, name: &str, x: V, y: V) -> R<V> {
        let op = NAT_OPS.iter().position(|&n| n == name).unwrap();
        let row = self.kvis(3 + op as u32);
        require!(row != NONE && self.env.nat_op(&self.tr, row) == 1 + op as u8);
        let f = self.mk_const(row, LL_EMPTY)?;
        self.apply_many(f, &[x, y])
    }

    fn nat_type(&mut self) -> R<V> {
        let row = self.kvis(0);
        require!(row != NONE);
        self.mk_const(row, LL_EMPTY)
    }

    fn nat_succ(&mut self, x: V) -> R<V> {
        let row = self.kvis(2);
        require!(row != NONE);
        let f = self.mk_const(row, LL_EMPTY)?;
        self.apply_many(f, &[x])
    }

    fn equation(&mut self, f: V, args: &[V], rhs: V) -> R<()> {
        let lhs = self.apply_many(f, args)?;
        require!(self.defeq(lhs, rhs)?);
        Ok(())
    }

    /// B(l) = ByteArray.mk (Array.mk UInt8 l). No assumption about
    /// UInt8's representation, or about the names of any accessors.
    fn validate_bytes(&mut self, row: u32, op: u8) -> R<()> {
        // The operation has been type-checked at its original position.
        // Its input may become constructible only later. Start afresh in
        // that prefix, keeping the trace and the same speculative budget.
        let of_nat = self.env.known_row(self.env.builtin_canon[UINT8_OF_NAT as usize]);
        require!(of_nat != NONE);
        self.sess_end = true;
        self.reset(self.consts.decl(row).max(self.consts.decl(of_nat)) + 1);
        let c = self.seq_consts(true).map_err(|_| Stop::Reject)?;
        let CKind::Defn { value, .. } = self.ci(row).kind else { return Err(Stop::Reject) };
        let f = self.eval(value.open(&self.tr, row, P_VALUE), EMPTY, 0)?;
        let l0 = self.ll_intern(&[ZERO]);
        let byte = self.mk_const(c.elem, LL_EMPTY)?;
        let list = self.mk_const(c.list, l0)?;
        let list_ty = self.apply(list, byte)?;
        let t = self.fresh(list_ty)?;
        let x = self.fresh(byte)?;
        let nil = self.mk_const(c.nil, l0)?;
        let nil = self.apply(nil, byte)?;
        let cons = self.mk_const(c.cons, l0)?;
        let xt = self.mk_app(cons, &[byte, x, t])?;
        let empty = self.wrap_list(c, nil)?;
        let tail = self.wrap_list(c, t)?;
        let full = self.wrap_list(c, xt)?;
        let zero = self.mk_nat(0u32.into())?;
        if op == BYTE_SIZE {
            self.equation(f, &[empty], zero)?;
            let n = self.apply(f, tail)?;
            let sn = self.nat_succ(n)?;
            return self.equation(f, &[full], sn);
        }
        require!(op == BYTE_GET);
        let nat = self.nat_type()?;
        let i = self.fresh(nat)?;
        let si = self.nat_succ(i)?;
        self.equation(f, &[empty, i], zero)?;
        let prev = self.apply_many(f, &[tail, i])?;
        self.equation(f, &[full, si], prev)?;
        // Check the head on an arbitrary tail for the *entire* alphabet.
        // Together with the two equations above this covers all indices.
        let of_nat = self.mk_const(c.of_nat, LL_EMPTY)?;
        for b in 0..=u8::MAX {
            let n = self.mk_nat(b.into())?;
            let y = self.apply(of_nat, n)?;
            let yt = self.mk_app(cons, &[byte, y, t])?;
            let a = self.wrap_list(c, yt)?;
            self.equation(f, &[a, zero], n)?;
        }
        Ok(())
    }

    fn validate_op(&mut self, row: u32, op: usize) -> R<()> {
        let CKind::Defn { value, .. } = &self.ci(row).kind else {
            return Err(Stop::Reject);
        };
        let f = self.eval(value.open(&self.tr, row, P_VALUE), EMPTY, 0)?;
        let nat = self.nat_type()?;
        let x = self.fresh(nat)?;
        let y = self.fresh(nat)?;
        let sx = self.nat_succ(x)?;
        let sy = self.nat_succ(y)?;
        let zero = self.mk_nat(0u32.into())?;
        let one = self.mk_nat(1u32.into())?;
        let two = self.mk_nat(2u32.into())?;
        let name = NAT_OPS[op];
        let prev = self.apply_many(f, &[x, y])?;
        if matches!(name, "beq" | "ble") {
            let yes = self.mk_bool(true)?.ok_or(Stop::Reject)?;
            let no = self.mk_bool(false)?.ok_or(Stop::Reject)?;
            self.equation(f, &[zero, zero], yes)?;
            self.equation(f, &[zero, sy], if name == "ble" { yes } else { no })?;
            self.equation(f, &[sx, zero], no)?;
            return self.equation(f, &[sx, sy], prev);
        }
        let (base, step) = match name {
            "add" => (x, self.nat_succ(prev)?),
            "sub" => {
                // P z := F z 1. Check P independently at both constructors
                // so no particular predecessor helper is required.
                self.equation(f, &[zero, one], zero)?;
                self.equation(f, &[sx, one], x)?;
                (x, self.apply_many(f, &[prev, one])?)
            }
            "mul" => (zero, self.nat_bin("add", prev, x)?),
            "pow" => (one, self.nat_bin("mul", prev, x)?),
            "shiftLeft" => {
                let twice = self.nat_bin("mul", two, x)?;
                (x, self.apply_many(f, &[twice, y])?)
            }
            "shiftRight" => (x, self.nat_bin("div", prev, two)?),
            "mod" | "div" => return self.check_division(f, x, sy, name == "mod"),
            "gcd" => return self.check_pair_loop(prev, x, y, None),
            "land" | "lor" | "xor" => return self.check_bitwise(prev, x, y, name),
            _ => unreachable!(),
        };
        self.equation(f, &[x, zero], base)?;
        self.equation(f, &[x, sy], step)
    }
}

/// A test of a Nat comparison, or of an arbitrary binary Boolean function
/// applied to the two parity bits.
#[derive(Clone, Copy)]
enum Guard {
    Comparison(V),
    Bits { op: V, a: V, b: V },
}

impl Worker {
    fn has_type(&mut self, value: V, ty: V) -> R<bool> {
        let got = self.infer_val(value)?;
        self.defeq(got, ty)
    }

    fn fn_domain(&mut self, f: V) -> R<V> {
        let ty = self.infer_val(f)?;
        let pi = self.whnf(ty)?;
        require!(self.is_pi_val(pi));
        self.bind_dom(pi)
    }

    /// Check the telescope as we vary the arguments of a closure from
    /// the file. infer_val alone assumes all applications are well typed.
    fn checked_apply(&mut self, mut f: V, args: &[V]) -> R<V> {
        for &a in args {
            let dom = self.fn_domain(f)?;
            require!(self.has_type(a, dom)?);
            f = self.apply_many(f, &[a])?;
        }
        Ok(f)
    }

    fn apply_proof(&mut self, f: V) -> R<V> {
        let dom = self.fn_domain(f)?;
        require!(self.is_prop_type(dom)?);
        let h = self.fresh(dom)?;
        self.apply_many(f, &[h])
    }

    fn bool_val(&mut self, b: bool) -> R<V> {
        self.mk_bool(b)?.ok_or(Stop::Reject)
    }

    fn bool_type(&mut self) -> R<V> {
        let t = self.bool_val(true)?;
        self.infer_val(t)
    }

    fn matches_guard(&mut self, v: V, guard: Guard) -> R<bool> {
        let boolean = self.bool_type()?;
        if !self.has_type(v, boolean)? {
            return Ok(false);
        }
        match guard {
            Guard::Comparison(expected) => self.defeq(v, expected),
            Guard::Bits { op, a, b } => {
                // In the older encoding, deciding equality via Decidable.rec
                // is extensionally the identity on the beq result.
                let v = self.whnf(v)?;
                let Val::Neu {
                    head: Head::FVar(id),
                    spine,
                } = self.val(v)
                else {
                    return Ok(false);
                };
                if !matches!(self.val(op), Val::Neu { head: Head::FVar(i), spine: EMPTY } if i == id) {
                    return Ok(false);
                }
                let Some(&[l, r]) = self.app_args(spine) else {
                    return Ok(false);
                };
                for (arg, want) in [(l, a), (r, b)] {
                    if !self.defeq(arg, want)? {
                        let [no, yes] = self.check_guard(arg, Guard::Comparison(want))?;
                        let ff = self.bool_val(false)?;
                        let tt = self.bool_val(true)?;
                        require!(self.defeq(no, ff)? && self.defeq(yes, tt)?);
                    }
                }
                Ok(true)
            }
        }
    }

    /// Split the actual stuck elimination on the required Boolean. Follow
    /// major premises only. In particular an occurrence in a dead branch
    /// cannot authorize a different guard. Replay the very same eliminators
    /// on both constructors. With proof-dependent branches the last
    /// argument is replaced by a fresh proof of its specialized domain.
    fn check_guard(&mut self, value: V, guard: Guard) -> R<[V; 2]> {
        let mut path = Vec::new();
        let mut v = value;
        loop {
            self.tick()?;
            let w = self.whnf(v)?;
            let (row, ll, sp) = self.const_head(w).ok_or(Stop::Reject)?;
            let CKind::Rec {
                nparams,
                nindices: 0,
                nmotives,
                nminors,
                ..
            } = self.ci(row).kind
            else {
                return Err(Stop::Reject);
            };
            let pos = (nparams + nmotives + nminors) as usize;
            let args = self.app_args(sp).ok_or(Stop::Reject)?;
            let &major = args.get(pos).ok_or(Stop::Reject)?;
            let f = self.mk_const(row, ll)?;
            let elim = self.apply_many(f, &args[..pos])?;
            // Only a proof may follow the major premise (Reflects
            // in the new encoding, an equality in the old one).
            require!(args.len() <= pos + 2);
            path.push((elim, major, args.len() == pos + 2));
            if self.matches_guard(major, guard)? {
                break;
            }
            v = major;
        }
        let mut cases = [self.bool_val(false)?, self.bool_val(true)?];
        for (f, major, proof) in path.into_iter().rev() {
            let dom = self.fn_domain(f)?;
            for result in &mut cases {
                let mut ctor = *result;
                if !self.has_type(ctor, dom)? {
                    // Older Decidable: the decision for b = true now
                    // mentions a constructor in place of b. Transport its
                    // tag only, rebuilding proof fields at the old index.
                    ctor = self.proof_ctor(ctor, dom)?;
                }
                let mut branch = self.checked_apply(f, &[ctor])?;
                if proof {
                    let original = self.apply_many(f, &[major])?;
                    let ty = self.fn_domain(original)?;
                    require!(self.is_prop_type(ty)?);
                    branch = self.apply_proof(branch)?;
                }
                *result = branch;
            }
        }
        let ty = self.infer_val(value)?;
        for v in cases {
            require!(self.has_type(v, ty)?);
        }
        Ok(cases)
    }

    fn proof_ctor(&mut self, v: V, ty: V) -> R<V> {
        let v = self.whnf(v)?;
        let (row, ll, ctor_sp) = self.const_head(v).ok_or(Stop::Reject)?;
        let CKind::Ctor {
            induct,
            nparams: 1,
            nfields: 1,
            ..
        } = self.ci(row).kind
        else {
            return Err(Stop::Reject);
        };
        let ty = self.whnf(ty)?;
        let (ind, _, sp) = self.const_head(ty).ok_or(Stop::Reject)?;
        require!(self.row_of(induct) == ind);
        let params = self.app_args(sp).ok_or(Stop::Reject)?;
        let actual = self.app_args(ctor_sp).ok_or(Stop::Reject)?;
        require!(params.len() == 1 && actual.len() == 2);
        require!(self.is_prop_type(params[0])? && self.is_prop_type(actual[0])?);
        let field = self.infer_val(actual[1])?;
        require!(self.is_prop_type(field)?);
        let c = self.mk_const(row, ll)?;
        let c = self.checked_apply(c, params)?;
        self.apply_proof(c)
    }

    /// Look for a call on the head reduction path. Selection by arity is
    /// only a way to find the candidate. Verify the entire call and its
    /// behavior below, without looking up any helper by name.
    fn find_call(&mut self, mut v: V, arity: usize, fuel: bool) -> R<(V, &'static [V])> {
        let nat = self.nat_type()?;
        loop {
            self.tick()?;
            v = self.force(v)?;
            v = self.whnf_core(v)?;
            if let Some((r, ll, sp)) = self.const_head(v)
                && self.visible(r)
                && let Some(args) = self.app_args(sp)
                && args.len() == arity
                && (!fuel || self.has_type(args[arity - 3], nat)?)
            {
                return Ok((self.mk_const(r, ll)?, args));
            }
            v = self.unfold_raw_c(v, true)?.ok_or(Stop::Reject)?;
        }
    }

    /// G fuel state h. The proof domain may depend on both arguments.
    fn loop_call(&mut self, g: V, fuel: V, state: V) -> R<V> {
        let call = self.checked_apply(g, &[fuel, state])?;
        let result = self.apply_proof(call)?;
        let nat = self.nat_type()?;
        require!(self.has_type(result, nat)?);
        Ok(result)
    }

    /// x < fuel initially. In a taken step y > 0 and y <= x,
    /// hence x - y < fuel - 1. The zero-fuel case is unreachable.
    fn check_division(&mut self, f: V, x: V, y: V, rem: bool) -> R<()> {
        let nat = self.nat_type()?;
        let zero = self.mk_nat(0u32.into())?;
        if !rem {
            self.equation(f, &[x, zero], zero)?;
        }
        let (start, entry) = if rem {
            self.equation(f, &[zero, zero], zero)?;
            self.equation(f, &[zero, y], zero)?;
            let sx = self.nat_succ(x)?;
            self.equation(f, &[sx, zero], sx)?;
            let v = self.apply_many(f, &[sx, y])?;
            let test = self.nat_bin("ble", y, sx)?;
            let [small, big] = self.check_guard(v, Guard::Comparison(test))?;
            require!(self.defeq(small, sx)?);
            (sx, big)
        } else {
            (x, self.apply_many(f, &[x, y])?)
        };
        let (head, args) = self.find_call(entry, 5, true)?;
        let g = self.checked_apply(head, &args[..2])?;
        let fuel = self.nat_succ(start)?;
        let call = self.loop_call(g, fuel, start)?;
        require!(self.defeq(entry, call)?);
        let k = self.fresh(nat)?;
        let n = self.fresh(nat)?;
        let sk = self.nat_succ(k)?;
        let step = self.loop_call(g, sk, n)?;
        let test = self.nat_bin("ble", y, n)?;
        let [done, more] = self.check_guard(step, Guard::Comparison(test))?;
        require!(self.defeq(done, if rem { n } else { zero })?);
        let next = self.nat_bin("sub", n, y)?;
        let rec = self.loop_call(g, k, next)?;
        let rhs = if rem { rec } else { self.nat_succ(rec)? };
        require!(self.defeq(more, rhs)?);
        Ok(())
    }

    fn check_bitwise(&mut self, v: V, x: V, y: V, name: &str) -> R<()> {
        let (bitwise, args) = self.find_call(v, 3, false)?;
        let f = args[0];
        let ft = self.fn_domain(bitwise)?;
        let b = self.bool_type()?;
        let u = self.fresh(b)?;
        let z = self.fresh(b)?;
        let op = self.fresh(ft)?;
        let r = self.checked_apply(op, &[u, z])?;
        require!(self.has_type(r, b)?);
        for l in [false, true] {
            for r in [false, true] {
                let lhs = self.bool_val(l)?;
                let rhs = self.bool_val(r)?;
                let want = self.bool_val(match name {
                    "land" => l & r,
                    "lor" => l | r,
                    "xor" => l ^ r,
                    _ => unreachable!(),
                })?;
                let cell = self.checked_apply(f, &[lhs, rhs])?;
                require!(self.has_type(cell, b)? && self.defeq(cell, want)?);
            }
        }
        let wrapper = self.checked_apply(bitwise, &[f, x, y])?;
        require!(self.defeq(v, wrapper)?);
        let generic = self.checked_apply(bitwise, &[op, x, y])?;
        self.check_pair_loop(generic, x, y, Some(op))
    }

    /// Extract the closure of the WF loop and the state constructor from
    /// the entry call. Either may capture a or b, so use entirely fresh
    /// variables in the induction step. A nonzero x falls strictly on
    /// both recursive paths (y % x or x / 2), preserving x < fuel.
    fn check_pair_loop(&mut self, entry: V, a: V, b: V, op: Option<V>) -> R<()> {
        let nat = self.nat_type()?;
        require!(self.has_type(entry, nat)?);
        let (head, args) = self.find_call(entry, 7, true)?;
        let g = self.checked_apply(head, &args[..4])?;
        let fuel = args[4];
        let init = self.nat_succ(a)?;
        if !self.defeq(fuel, init)? {
            let test = self.nat_bin("beq", init, init)?;
            for side in self.check_guard(fuel, Guard::Comparison(test))? {
                require!(self.defeq(side, init)?);
            }
        }
        let pair = self.whnf(args[5])?;
        let (row, ll, sp) = self.const_head(pair).ok_or(Stop::Reject)?;
        let fields = self.app_args(sp).ok_or(Stop::Reject)?;
        require!(fields.len() >= 2);
        let ctor = self.mk_const(row, ll)?;
        let pair = self.checked_apply(ctor, &fields[..fields.len() - 2])?;
        let state = self.checked_apply(pair, &[a, b])?;
        let call = self.loop_call(g, fuel, state)?;
        require!(self.defeq(entry, call)?);

        let k = self.fresh(nat)?;
        let x = self.fresh(nat)?;
        let y = self.fresh(nat)?;
        let sk = self.nat_succ(k)?;
        let state = self.checked_apply(pair, &[x, y])?;
        let step = self.loop_call(g, sk, state)?;
        let zero = self.mk_nat(0u32.into())?;
        let test = self.nat_bin("beq", x, zero)?;
        let [more, base] = self.check_guard(step, Guard::Comparison(test))?;
        if let Some(op) = op {
            let ff = self.bool_val(false)?;
            let tt = self.bool_val(true)?;
            let select_y = self.apply_many(op, &[ff, tt])?;
            let [off, on] = self.check_guard(base, Guard::Comparison(select_y))?;
            require!(self.defeq(off, zero)? && self.defeq(on, y)?);
            let test = self.nat_bin("beq", y, zero)?;
            let [more, base] = self.check_guard(more, Guard::Comparison(test))?;
            let select_x = self.apply_many(op, &[tt, ff])?;
            let [off, on] = self.check_guard(base, Guard::Comparison(select_x))?;
            require!(self.defeq(off, zero)? && self.defeq(on, x)?);
            let two = self.mk_nat(2u32.into())?;
            let one = self.mk_nat(1u32.into())?;
            let dx = self.nat_bin("div", x, two)?;
            let dy = self.nat_bin("div", y, two)?;
            let next = self.checked_apply(pair, &[dx, dy])?;
            let rec = self.loop_call(g, k, next)?;
            let twice = self.nat_bin("add", rec, rec)?;
            let odd = self.nat_succ(twice)?;
            let rx = self.nat_bin("mod", x, two)?;
            let ry = self.nat_bin("mod", y, two)?;
            let a = self.nat_bin("beq", rx, one)?;
            let b = self.nat_bin("beq", ry, one)?;
            let [off, on] = self.check_guard(more, Guard::Bits { op, a, b })?;
            require!(self.defeq(off, twice)? && self.defeq(on, odd)?);
        } else {
            require!(self.defeq(base, y)?);
            let rem = self.nat_bin("mod", y, x)?;
            let next = self.checked_apply(pair, &[rem, x])?;
            let rec = self.loop_call(g, k, next)?;
            require!(self.defeq(more, rec)?);
        }
        Ok(())
    }
}
