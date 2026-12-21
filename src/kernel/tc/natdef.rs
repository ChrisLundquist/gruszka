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
//! equality (Lean4Lean's `checkDef` in `Primitive.lean` does the same):
//!
//! ```text
//! add        add x 0 = x              add x (succ y) = succ (add x y)
//! sub        sub x 0 = x              sub x (succ y) = pred (sub x y)
//!            pred 0 = 0               pred (succ x) = x
//! mul        mul x 0 = 0              mul x (succ y) = add (mul x y) x
//! pow        pow x 0 = 1              pow x (succ y) = mul (pow x y) x
//! shiftLeft  shl x 0 = x              shl x (succ y) = shl (mul 2 x) y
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
//! - An equation that names another operation (`pred`, `add`, `mul`)
//!   needs that constant declared before this one. `add` and `mul` must be
//!   the built-in operations, so their own declarations, earlier in the
//!   file, passed this check or the file is rejected there (the verdict is
//!   the first failure in file order). `Nat.pred` is no built-in: its two
//!   equations are checked here, through the constant, which unfolds like
//!   any definition.
//! - Other operations the body uses are computed natively on literals as
//!   everywhere: each was declared before, and answers for itself.
//!
//! Not checked here, and trusted as before: `div`, `mod`, `gcd`, `land`,
//! `lor`, `xor` and `shiftRight`, whose definitions recurse on fuel or by
//! well-founded recursion and satisfy no such equation by reduction alone.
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
const BEQ: usize = 6;
const BLE: usize = 7;
const SHIFT_LEFT: usize = 11;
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

impl Worker {
    /// Declaration `row` is the built-in operation `NAT_OPS[op]` with the
    /// value `value`, already checked against its type. No free variable is
    /// in scope.
    pub(super) fn nat_def_check(&mut self, value: u32, op: usize) -> R<()> {
        if !matches!(op, ADD | SUB | MUL | BEQ | BLE | SHIFT_LEFT | POW) {
            return Ok(());
        }
        self.tr.recheck();
        let nat = self.kvis(0);
        if nat == NONE {
            return fail(op, "Nat is not declared before it");
        }
        let nat = self.mk_const(nat, LL_EMPTY)?;
        let d0 = self.vdepth;
        let x = self.open_var(nat)?;
        let y = match self.open_var(nat) {
            Ok(y) => y,
            Err(e) => {
                self.close_var(x, d0);
                return Err(e);
            }
        };
        let r = self.nat_def_eqs(value, op, x, y);
        self.close_var(y, d0 + 1);
        self.close_var(x, d0);
        r
    }

    fn nat_def_eqs(&mut self, value: u32, op: usize, x: V, y: V) -> R<()> {
        let f = self.eval(value, EMPTY, 0)?;
        let zero = self.nd_known(op, 1, "Nat.zero")?;
        let succ = self.nd_known(op, 2, "Nat.succ")?;
        let sy = self.apply(succ, y)?;
        let fx0 = self.mk_app(f, &[x, zero])?;
        let fxy = self.mk_app(f, &[x, y])?;
        let fxsy = self.mk_app(f, &[x, sy])?;
        let n = NAT_OPS[op];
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
                let sx = self.apply(succ, x)?;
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
                let one = self.apply(succ, zero)?;
                self.nd_eq(op, fx0, one, "pow x 0 = 1")?;
                let r = self.mk_app(mul, &[fxy, x])?;
                self.nd_eq(op, fxsy, r, "pow x (succ y) = Nat.mul (pow x y) x")
            }
            SHIFT_LEFT => {
                let mul = self.nd_op(op, MUL)?;
                let one = self.apply(succ, zero)?;
                let two = self.apply(succ, one)?;
                self.nd_eq(op, fx0, x, "shiftLeft x 0 = x")?;
                let x2 = self.mk_app(mul, &[two, x])?;
                let r = self.mk_app(f, &[x2, y])?;
                self.nd_eq(op, fxsy, r, "shiftLeft x (succ y) = shiftLeft (Nat.mul 2 x) y")
            }
            BEQ | BLE => {
                let tru = self.nd_known(op, 24, "Bool.true")?;
                let fal = self.nd_known(op, 25, "Bool.false")?;
                let sx = self.apply(succ, x)?;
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

    /// The built-in `BUILTINS[i]` (a constructor of Nat or Bool) as a value.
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
}
