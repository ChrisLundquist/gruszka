//! A Nat operation the kernel computes natively is checked against its
//! own definition, at its own declaration (README, Nat arithmetic).
//!
//! The loader makes a constant the built-in operation from its signature
//! alone (`op_own`, env.rs), and `reduce_nat` then computes it on literals
//! without looking at its body. A body that computes something else would
//! make the two disagree, and a file could prove `False` from that with no
//! axiom. So when the declaration of such a constant is checked, after its
//! type and value, its body must satisfy the operation's defining
//! equations over free variables, by the kernel's own definitional
//! equality (Lean4Lean's `checkDef` in `Primitive.lean` checks the same
//! equations):
//!
//! ```text
//! add        add x 0 = x              add x (succ y) = succ (add x y)
//! sub        sub x 0 = x              sub x (succ y) = pred (sub x y)
//!            pred 0 = 0               pred (succ x) = x
//! mul        mul x 0 = 0              mul x (succ y) = add (mul x y) x
//! pow        pow x 0 = 1              pow x (succ y) = mul (pow x y) x
//! shiftLeft  shl x 0 = x              shl x (succ y) = shl (mul 2 x) y
//! shiftRight shr x 0 = x              shr x (succ y) = div (shr x y) 2
//! beq, ble   f 0 0 = true             f (succ x) 0 = false
//!            f 0 (succ x) = false for beq, true for ble
//!            f (succ x) (succ y) = f x y
//! ```
//!
//! Equations that hold for variables hold for every numeral put in their
//! place, and each set determines its function on numerals, so a body that
//! passes computes what `reduce_nat` computes.
//!
//! What the equations are checked with:
//!
//! - The left sides apply the *body* (the value term, evaluated), not the
//!   constant. The constant is not visible in its own declaration, so no
//!   value made here has it as its head, and no rule keyed on the
//!   operation's row (`reduce_nat`, the stop of a derivation, the ground
//!   machine's fold, lazy delta's fold) can answer for it: the equations
//!   hold only by reducing the body.
//! - `zero` and `succ` are the constants `Nat.zero` and `Nat.succ`, the
//!   built-in ones (the loader's `nat_ok`, which made the constant the
//!   operation), `true` and `false` the built-in Bool's.
//! - An equation that names another operation (`pred`, `add`, `mul`,
//!   `div`, and for `div` and `mod` below `ble` and `sub`) needs that
//!   constant declared before this one. The operations must be the
//!   built-in ones, so their own declarations, earlier in the file, passed
//!   this check or the file is rejected there (the verdict is the first
//!   failure in file order). `Nat.pred` is no built-in: its two equations
//!   are checked here, through the constant, which unfolds like any
//!   definition.
//! - Other operations the body uses are computed natively on literals as
//!   everywhere: each was declared before, and answers for itself.
//!
//! # div and mod
//!
//! Lean defines both by recursion on fuel, through a helper (`Nat.div.go`,
//! `Nat.modCore.go`) that tests `y ≤ x` with a decidable conditional. No
//! equation in `div` itself holds by reduction (the recursive call has
//! other fuel), so the check is of two facts, each over variables:
//!
//! ```text
//! div x y                  = go y _ (succ x) x _      when ble 1 y = true
//!                          = 0                        when ble 1 y = false
//! go y hy (succ fuel) x h  = succ (go y hy fuel (sub x y) _)
//!                                                     when ble y x = true
//!                          = 0                        when ble y x = false
//!
//! mod 0 y                  = 0
//! mod (succ x) y           = go y _ (succ (succ x)) (succ x) _
//!                                 when ble y (succ x) = true and ble 1 y = true
//!                          = succ x                   when either is false
//! go y hy (succ fuel) x h  = go y hy fuel (sub x y) _ when ble y x = true
//!                          = x                        when ble y x = false
//! ```
//!
//! (`_`: any term; `go`'s facts are over every `hy` and `h`, so whatever
//! stands there is an instance.) From them, by induction on the fuel,
//! which starts above `x` and loses one where `x` loses `y ≥ 1`: `div`
//! and `mod` are the quotient and the remainder on numerals, with `x / 0 =
//! 0` and `x % 0 = x` as the native arithmetic has them.
//!
//! "When `ble a b = true`" is checked by cases (`nd_walk`, `nd_split`):
//! the term is reduced until it is a recursor application stuck on a major
//! premise that is, or is in turn stuck on, a Bool definitionally equal to
//! `Nat.ble a b`; that one premise is replaced by `Bool.true` and by
//! `Bool.false`, and each of the two terms is reduced further. This does
//! not depend on how `Decidable` is declared (a Bool with a proof, or two
//! constructors reached through `Bool.decEq`): only on the decision coming
//! down to `Nat.ble`, which is the built-in, checked operation. For a
//! closed instance in which `Nat.ble a b` computes to `true`, the original
//! term reduces to that instance of the `true` term (the replaced premise
//! was equal to it), so what is shown of the `true` term holds of the
//! original there. The `true` term itself need not be well typed over the
//! variables (a proof in it may state `ble a b = true` of the unreplaced
//! `ble a b`); its closed instances in which the condition holds are, and
//! every step of the comparison is stable under substitution.
//!
//! Not checked here, and trusted as before: `gcd`, `land`, `lor` and
//! `xor`, defined by well-founded recursion (`land`, `lor`, `xor` through
//! `Nat.bitwise`), which satisfy no equation by reduction alone.
//!
//! Kompot: the equations name constants the declaration's own records need
//! not name (`Nat.pred`, `Nat.add`, `Nat.mul`), which the static key's
//! table of implied names does not list. The reads are traced like any
//! other, and the declaration is marked recheck, so it is checked again in
//! every run instead of carried.
use super::*;

/// The operations whose definitions are checked (indices into `NAT_OPS`).
const ADD: usize = 0;
const SUB: usize = 1;
const MUL: usize = 2;
const DIV: usize = 3;
const MOD: usize = 4;
const BEQ: usize = 6;
const BLE: usize = 7;
const SHIFT_LEFT: usize = 11;
const SHIFT_RIGHT: usize = 12;
const POW: usize = 13;

/// The verdict on an operation whose definition fails its check: the one
/// place that chooses it. A rejection, as Lean4Lean gives ("invalid form
/// for primitive def"). The file is one Lean's own kernel may accept (it
/// checks no definition against its arithmetic): `decline` here instead
/// would say "cannot judge".
#[cold]
fn fail<T>(op: usize, why: impl std::fmt::Display) -> R<T> {
    reject(format!("the kernel computes Nat.{0} natively and its definition does not agree: {why}", NAT_OPS[op]))
}

#[cold]
fn nd_shape<T>(op: usize, name: &str) -> R<T> {
    fail(op, format_args!("{name} does not take a Nat, a proof, a Nat, a Nat and a proof to a Nat"))
}

/// What a term came to under answers to the conditions it tests
/// (`nd_walk`): `on[i]` is the answer assumed for condition `i`, `None`
/// where the reduction did not come to test it.
struct Leaf {
    v: V,
    on: [Option<bool>; 2],
}

/// The helper `Nat.div` or `Nat.modCore` recurses through, and the
/// variables its fact is stated over.
struct Go {
    row: u32,
    c: V,
    name: &'static str,
    hy: V,
    fuel: V,
}

impl Worker {
    /// Declaration `row` is the built-in operation `NAT_OPS[op]` with the
    /// value `value`, already checked against its type. No free variable is
    /// in scope.
    pub(super) fn nat_def_check(&mut self, value: u32, op: usize) -> R<()> {
        if !matches!(op, ADD | SUB | MUL | DIV | MOD | BEQ | BLE | SHIFT_LEFT | SHIFT_RIGHT | POW) {
            return Ok(());
        }
        self.tr.recheck();
        let d0 = self.vdepth;
        let mut vars: Vec<V> = Vec::new();
        let r = self.nat_def_eqs(value, op, &mut vars);
        for (i, &x) in vars.iter().enumerate().rev() {
            self.close_var(x, d0 + i as u32);
        }
        r
    }

    /// A variable of type `ty`, in scope until the check ends.
    fn nd_var(&mut self, vars: &mut Vec<V>, ty: V) -> R<V> {
        let x = self.open_var(ty)?;
        vars.push(x);
        Ok(x)
    }

    fn nat_def_eqs(&mut self, value: u32, op: usize, vars: &mut Vec<V>) -> R<()> {
        let nat = self.nd_known(op, 0, "Nat")?;
        let x = self.nd_var(vars, nat)?;
        let y = self.nd_var(vars, nat)?;
        let f = self.eval(value, EMPTY, 0)?;
        let zero = self.nd_known(op, 1, "Nat.zero")?;
        let succ = self.nd_known(op, 2, "Nat.succ")?;
        let sx = self.apply(succ, x)?;
        let sy = self.apply(succ, y)?;
        let one = self.apply(succ, zero)?;
        let two = self.apply(succ, one)?;
        let fx0 = self.mk_app(f, &[x, zero])?;
        let fxy = self.mk_app(f, &[x, y])?;
        let fxsy = self.mk_app(f, &[x, sy])?;
        let n = NAT_OPS[op];
        let k = self.env.known;
        match op {
            ADD => {
                self.nd_eq(op, fx0, x, "add x 0 = x")?;
                let r = self.apply(succ, fxy)?;
                self.nd_eq(op, fxsy, r, "add x (succ y) = succ (add x y)")
            }
            SUB => {
                let pred = self.nd_pred(op)?;
                let p0 = self.apply(pred, zero)?;
                self.nd_eq(op, p0, zero, "Nat.pred 0 = 0")?;
                let psx = self.apply(pred, sx)?;
                self.nd_eq(op, psx, x, "Nat.pred (succ x) = x")?;
                self.nd_eq(op, fx0, x, "sub x 0 = x")?;
                let r = self.apply(pred, fxy)?;
                self.nd_eq(op, fxsy, r, "sub x (succ y) = Nat.pred (sub x y)")
            }
            MUL => {
                let add = self.nd_op(op, ADD)?;
                self.nd_eq(op, fx0, zero, "mul x 0 = 0")?;
                let r = self.mk_app(add, &[fxy, x])?;
                self.nd_eq(op, fxsy, r, "mul x (succ y) = Nat.add (mul x y) x")
            }
            POW => {
                let mul = self.nd_op(op, MUL)?;
                self.nd_eq(op, fx0, one, "pow x 0 = 1")?;
                let r = self.mk_app(mul, &[fxy, x])?;
                self.nd_eq(op, fxsy, r, "pow x (succ y) = Nat.mul (pow x y) x")
            }
            SHIFT_LEFT => {
                let mul = self.nd_op(op, MUL)?;
                self.nd_eq(op, fx0, x, "shiftLeft x 0 = x")?;
                let x2 = self.mk_app(mul, &[two, x])?;
                let r = self.mk_app(f, &[x2, y])?;
                self.nd_eq(op, fxsy, r, "shiftLeft x (succ y) = shiftLeft (Nat.mul 2 x) y")
            }
            SHIFT_RIGHT => {
                let div = self.nd_op(op, DIV)?;
                self.nd_eq(op, fx0, x, "shiftRight x 0 = x")?;
                let r = self.mk_app(div, &[fxy, two])?;
                self.nd_eq(op, fxsy, r, "shiftRight x (succ y) = Nat.div (shiftRight x y) 2")
            }
            BEQ | BLE => {
                let tru = self.nd_known(op, 24, "Bool.true")?;
                let fal = self.nd_known(op, 25, "Bool.false")?;
                let f00 = self.mk_app(f, &[zero, zero])?;
                self.nd_eq(op, f00, tru, &format!("{n} 0 0 = true"))?;
                let f0s = self.mk_app(f, &[zero, sx])?;
                if op == BEQ {
                    self.nd_eq(op, f0s, fal, "beq 0 (succ x) = false")?;
                } else {
                    self.nd_eq(op, f0s, tru, "ble 0 (succ x) = true")?;
                }
                let fs0 = self.mk_app(f, &[sx, zero])?;
                self.nd_eq(op, fs0, fal, &format!("{n} (succ x) 0 = false"))?;
                let fss = self.mk_app(f, &[sx, sy])?;
                self.nd_eq(op, fss, fxy, &format!("{n} (succ x) (succ y) = {n} x y"))
            }
            DIV => {
                let ble = self.nd_op(op, BLE)?;
                let go = self.nd_go(op, vars, k.nat_div_go, "Nat.div.go", nat, x, y)?;
                // div x y, by whether 1 ≤ y
                let c = self.mk_app(ble, &[one, y])?;
                for l in self.nd_walk(op, fxy, go.row, &[c])? {
                    match l.on[0] {
                        Some(true) => self.nd_call(op, l.v, &go, [y, sx, x], false, "div x y = Nat.div.go y _ (succ x) x _ when Nat.ble 1 y = true")?,
                        Some(false) => self.nd_eq(op, l.v, zero, "div x y = 0 when Nat.ble 1 y = false")?,
                        None => return fail(op, "div x y does not come to a test of Nat.ble 1 y"),
                    }
                }
                self.nd_fuel(op, vars, &go, x, y, zero, true)
            }
            MOD => {
                let ble = self.nd_op(op, BLE)?;
                let go = self.nd_go(op, vars, k.nat_mod_go, "Nat.modCore.go", nat, x, y)?;
                let f0y = self.mk_app(f, &[zero, y])?;
                self.nd_eq(op, f0y, zero, "mod 0 y = 0")?;
                // mod (succ x) y, by whether y ≤ succ x and whether 1 ≤ y
                let fsxy = self.mk_app(f, &[sx, y])?;
                let c1 = self.mk_app(ble, &[y, sx])?;
                let c2 = self.mk_app(ble, &[one, y])?;
                let ssx = self.apply(succ, sx)?;
                for l in self.nd_walk(op, fsxy, go.row, &[c1, c2])? {
                    match l.on {
                        [Some(false), _] | [_, Some(false)] => {
                            self.nd_eq(op, l.v, sx, "mod (succ x) y = succ x when Nat.ble y (succ x) = false or Nat.ble 1 y = false")?
                        }
                        [Some(true), Some(true)] => self.nd_call(
                            op,
                            l.v,
                            &go,
                            [y, ssx, sx],
                            false,
                            "mod (succ x) y = Nat.modCore.go y _ (succ (succ x)) (succ x) _ when Nat.ble y (succ x) = true and Nat.ble 1 y = true",
                        )?,
                        _ => return fail(op, "mod (succ x) y does not come to tests of Nat.ble y (succ x) and Nat.ble 1 y"),
                    }
                }
                self.nd_fuel(op, vars, &go, x, y, x, false)
            }
            _ => Ok(()),
        }
    }

    /// One equation, by the kernel's definitional equality.
    fn nd_eq(&mut self, op: usize, lhs: V, rhs: V, eq: &str) -> R<()> {
        if self.defeq(lhs, rhs)? {
            return Ok(());
        }
        fail(op, format_args!("{eq} does not hold by definition"))
    }

    /// The built-in `BUILTINS[i]` (Nat, Bool's or Nat's constructor) as a
    /// value.
    fn nd_known(&mut self, op: usize, i: u32, name: &str) -> R<V> {
        let r = self.kvis(i);
        if r == NONE {
            return fail(op, format_args!("{name} is not declared before it"));
        }
        self.check_safety(r)?;
        self.mk_const(r, LL_EMPTY)
    }

    /// The operation `NAT_OPS[j]` an equation of `NAT_OPS[op]` names: the
    /// built-in one, declared before (its own declaration answers for its
    /// definition).
    fn nd_op(&mut self, op: usize, j: usize) -> R<V> {
        let c = self.env.known.nat_ops[j];
        let r = if c == NONE { NONE } else { self.env.known_row(c) };
        if r == NONE || !self.visible(r) || self.env.nat_op(&self.tr, r) != 1 + j as u8 {
            return fail(
                op,
                format_args!("its equations are stated with Nat.{0}, and Nat.{0} is not declared before it as the built-in operation", NAT_OPS[j]),
            );
        }
        self.check_safety(r)?;
        self.mk_const(r, LL_EMPTY)
    }

    /// `Nat.pred` for the equations of `Nat.sub`: a safe definition of
    /// type `Nat → Nat` declared before (its own two equations are the
    /// caller's to check).
    fn nd_pred(&mut self, op: usize) -> R<V> {
        let k = self.env.known;
        let r = if k.nat_pred == NONE { NONE } else { self.env.known_row(k.nat_pred) };
        if r == NONE || !self.visible(r) {
            return fail(op, "its equations are stated with Nat.pred, and Nat.pred is not declared before it");
        }
        // found by a name of the kernel's making: a read of its sig
        self.tr.builtin(r);
        if !k.nat_pred_ok {
            return fail(op, "its equations are stated with Nat.pred, and Nat.pred is not a safe definition of type Nat → Nat");
        }
        self.check_safety(r)?;
        self.mk_const(r, LL_EMPTY)
    }

    /// The helper `name` (canonical name `canon`) of `div` or `mod`: a safe
    /// definition without universe parameters declared before, taking `y`,
    /// a proof, the fuel, `x` and a proof to a Nat. Its type is read off
    /// at variables, `hy` and `fuel` the ones its fact is then stated
    /// over; the types of the two proofs are whatever the helper says.
    fn nd_go(&mut self, op: usize, vars: &mut Vec<V>, canon: u32, name: &'static str, nat: V, x: V, y: V) -> R<Go> {
        let r = if canon == NONE { NONE } else { self.env.known_row(canon) };
        if r == NONE || !self.visible(r) {
            return fail(op, format_args!("its recursion is expected through {name}, and {name} is not declared before it"));
        }
        // found by a name of the kernel's making: a read of its sig
        self.tr.builtin(r);
        let ci = self.ci(r);
        if !ci.lparams.is_empty() || !matches!(ci.kind, CKind::Defn { safety: 0, .. }) {
            return fail(op, format_args!("{name} is not a safe definition without universe parameters"));
        }
        self.check_safety(r)?;
        let c = self.mk_const(r, LL_EMPTY)?;
        let t = self.infer_val(c)?;
        // y
        let Some((p, d)) = self.nd_pi(t)? else { return nd_shape(op, name) };
        if !self.defeq(d, nat)? {
            return nd_shape(op, name);
        }
        let t = self.bind_body(p, y)?;
        // hy
        let Some((p, d)) = self.nd_pi(t)? else { return nd_shape(op, name) };
        let hy = self.nd_var(vars, d)?;
        let t = self.bind_body(p, hy)?;
        // fuel
        let Some((p, d)) = self.nd_pi(t)? else { return nd_shape(op, name) };
        if !self.defeq(d, nat)? {
            return nd_shape(op, name);
        }
        let fuel = self.nd_var(vars, nat)?;
        let t = self.bind_body(p, fuel)?;
        // x
        let Some((p, d)) = self.nd_pi(t)? else { return nd_shape(op, name) };
        if !self.defeq(d, nat)? {
            return nd_shape(op, name);
        }
        let t = self.bind_body(p, x)?;
        // h
        let Some((p, d)) = self.nd_pi(t)? else { return nd_shape(op, name) };
        let h = self.nd_var(vars, d)?;
        let t = self.bind_body(p, h)?;
        if !self.defeq(t, nat)? {
            return nd_shape(op, name);
        }
        Ok(Go { row: r, c, name, hy, fuel })
    }

    /// The type `t` as a function type and its domain, if it is one.
    fn nd_pi(&mut self, t: V) -> R<Option<(V, V)>> {
        let t = self.whnf(t)?;
        if !self.is_pi_val(t) {
            return Ok(None);
        }
        let d = self.bind_dom(t)?;
        Ok(Some((t, d)))
    }

    /// The helper's own fact, over `y`, `hy`, `fuel`, `x` and `h`:
    /// `go y hy (succ fuel) x h` is `stop` when `Nat.ble y x = false`, and
    /// `go y hy fuel (Nat.sub x y) _` when it is `true`, under a `succ`
    /// when `count` (the quotient counts the steps).
    fn nd_fuel(&mut self, op: usize, vars: &mut Vec<V>, go: &Go, x: V, y: V, stop: V, count: bool) -> R<()> {
        let ble = self.nd_op(op, BLE)?;
        let sub = self.nd_op(op, SUB)?;
        let succ = self.nd_known(op, 2, "Nat.succ")?;
        let name = go.name;
        let sf = self.apply(succ, go.fuel)?;
        let g4 = self.mk_app(go.c, &[y, go.hy, sf, x])?;
        // h: a proof of whatever the helper asks of x and succ fuel
        let t = self.infer_val(g4)?;
        let Some((_, d)) = self.nd_pi(t)? else { return nd_shape(op, name) };
        let h = self.nd_var(vars, d)?;
        let lhs = self.apply(g4, h)?;
        // one unfolding of the helper itself, which `nd_walk` would stop at
        let Some(body) = self.unfold_raw_c(lhs, true)? else {
            return fail(op, format_args!("{name} does not unfold"));
        };
        let c = self.mk_app(ble, &[y, x])?;
        let xy = self.mk_app(sub, &[x, y])?;
        let (so, no) = if count {
            ("= succ (go y hy fuel (Nat.sub x y) _) when Nat.ble y x = true", "= 0 when Nat.ble y x = false")
        } else {
            ("= go y hy fuel (Nat.sub x y) _ when Nat.ble y x = true", "= x when Nat.ble y x = false")
        };
        for l in self.nd_walk(op, body, go.row, &[c])? {
            match l.on[0] {
                Some(true) => {
                    let what = format!("{name} y hy (succ fuel) x h {so}");
                    let mut v = l.v;
                    if count {
                        let Some(p) = self.nat_succ_pred(v)? else { return fail(op, format_args!("{what} does not hold by definition")) };
                        let ls = self.nd_walk(op, p, go.row, &[])?;
                        v = ls[0].v;
                    }
                    self.nd_call(op, v, go, [y, go.fuel, xy], true, &what)?
                }
                Some(false) => self.nd_eq(op, l.v, stop, &format!("{name} y hy (succ fuel) x h {no}"))?,
                None => return fail(op, format_args!("{name} y hy (succ fuel) x h does not come to a test of Nat.ble y x")),
            }
        }
        Ok(())
    }

    /// `v` is a call of the helper: `go a[0] _ a[1] a[2] _`. Either the
    /// constant applied to five arguments, the first, third and fourth of
    /// them the ones asked for; or, `through` (inside the helper, whose
    /// recursive call is no application of the constant but of the value
    /// its recursor made for smaller fuel), an application to one last
    /// argument of what `go a[0] hy a[1] a[2]` is.
    fn nd_call(&mut self, op: usize, v: V, go: &Go, a: [V; 3], through: bool, what: &str) -> R<()> {
        let no = || fail(op, format_args!("{what} does not hold by definition"));
        let w = self.whnf_core(v)?;
        if let Some((row, _, spine)) = self.const_head(w)
            && row == go.row
        {
            let Some(args) = self.app_args(spine) else { return no() };
            if args.len() != 5 {
                return no();
            }
            for (i, e) in [(0, a[0]), (2, a[1]), (3, a[2])] {
                if !self.defeq(args[i], e)? {
                    return no();
                }
            }
            return Ok(());
        }
        if !through {
            return no();
        }
        let Val::Neu { head, spine } = self.val(w) else { return no() };
        let n = self.sp.len(spine);
        if n == 0 || self.sp.args(spine)[n - 1] & PROJ_BIT != 0 {
            return no();
        }
        let f = self.neu_prefix(head, spine, n - 1)?;
        let e = self.mk_app(go.c, &[a[0], go.hy, a[1], a[2]])?;
        if self.defeq(f, e)? { Ok(()) } else { no() }
    }

    /// What `v` comes to under each answer to the conditions `conds` (Bool
    /// values `Nat.ble a b` over the variables) that its reduction tests.
    /// The constant `stop` is not unfolded: a leaf is an application of
    /// it, or a term that reduces no further (weak head normal form, or
    /// stuck on something that is none of the conditions left).
    fn nd_walk(&mut self, op: usize, v: V, stop: u32, conds: &[V]) -> R<Vec<Leaf>> {
        let tru = self.nd_known(op, 24, "Bool.true")?;
        let fal = self.nd_known(op, 25, "Bool.false")?;
        let mut out = Vec::new();
        let mut steps = 4096u32;
        self.nd_walk_in(v, stop, conds, (tru, fal), [None; 2], &mut out, &mut steps)?;
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn nd_walk_in(&mut self, v: V, stop: u32, conds: &[V], tf: (V, V), on: [Option<bool>; 2], out: &mut Vec<Leaf>, steps: &mut u32) -> R<()> {
        let mut v = v;
        loop {
            let w = self.whnf_core(v)?;
            if *steps == 0 {
                out.push(Leaf { v: w, on });
                return Ok(());
            }
            *steps -= 1;
            let Some((row, _, _)) = self.const_head(w) else {
                out.push(Leaf { v: w, on });
                return Ok(());
            };
            if row != stop {
                if matches!(self.ci(row).kind, CKind::Rec { .. }) {
                    for i in 0..conds.len() {
                        if on[i].is_some() {
                            continue;
                        }
                        if let Some((t, e)) = self.nd_split(w, conds[i], tf, 8)? {
                            let mut a = on;
                            a[i] = Some(true);
                            self.nd_walk_in(t, stop, conds, tf, a, out, steps)?;
                            a[i] = Some(false);
                            return self.nd_walk_in(e, stop, conds, tf, a, out, steps);
                        }
                    }
                } else if let Some(u) = self.unfold_raw_c(w, false)? {
                    v = u;
                    continue;
                }
            }
            out.push(Leaf { v: w, on });
            return Ok(());
        }
    }

    /// `w`, a recursor application stuck on its major premise, with the
    /// Bool `cond` at the bottom of that (the major premise itself, or the
    /// one its major premise is stuck on, and so on inwards, at most
    /// `depth` deep) replaced by `Bool.true` and by `Bool.false`. `None`
    /// when `w` is not stuck on `cond`.
    fn nd_split(&mut self, w: V, cond: V, tf: (V, V), depth: u32) -> R<Option<(V, V)>> {
        let Some((row, llr, spine)) = self.const_head(w) else { return Ok(None) };
        let CKind::Rec { nparams, nindices, nmotives, nminors, .. } = &self.ci(row).kind else { return Ok(None) };
        let mi = (*nparams + *nmotives + *nminors + *nindices) as usize;
        let Some(args) = self.app_args(spine) else { return Ok(None) };
        if args.len() <= mi {
            return Ok(None);
        }
        let m = self.whnf(args[mi])?;
        let (mt, mf) = if self.nd_is(m, cond)? {
            tf
        } else if depth == 0 {
            return Ok(None);
        } else {
            match self.nd_split(m, cond, tf, depth - 1)? {
                Some(p) => p,
                None => return Ok(None),
            }
        };
        let head = self.mk_const(row, llr)?;
        let mut a: Vec<V> = args.to_vec();
        a[mi] = mt;
        let t = self.mk_app(head, &a)?;
        a[mi] = mf;
        let e = self.mk_app(head, &a)?;
        Ok(Some((t, e)))
    }

    /// Is `m` (in weak head normal form) a Bool, and the condition `cond`?
    fn nd_is(&mut self, m: V, cond: V) -> R<bool> {
        let k = self.env.known;
        let bool_ = if k.bool == NONE { NONE } else { self.env.known_row(k.bool) };
        if bool_ == NONE || !matches!(self.val(m), Val::Neu { .. }) {
            return Ok(false);
        }
        let t = self.infer_val(m)?;
        let t = self.whnf(t)?;
        match self.const_head(t) {
            Some((r, _, EMPTY)) if r == bool_ => self.defeq(m, cond),
            _ => Ok(false),
        }
    }
}
