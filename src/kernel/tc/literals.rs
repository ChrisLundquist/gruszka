//! Sequence literals denote ordinary applications in the checked prefix.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Seq {
    pub ty: u32,
    pub list: u32,
    pub nil: u32,
    pub cons: u32,
    pub elem: u32,
    pub of_nat: u32,
    pub wrap: u32,
    // Only byte arrays have an inner wrapper (Array.mk).
    pub array_mk: Option<u32>,
}

impl Worker {
    /// One gate for both typing and expansion. kvis also records the
    /// signature of each implicit dependency, including the inductive blocks.
    pub(super) fn seq_consts(&self, bytes: bool) -> Result<Seq, &'static str> {
        let row = |i| {
            let r = self.kvis(i);
            if r == NONE {
                return Err(if bytes {
                    "a byte array literal needs ByteArray, Array, UInt8.ofNat and their dependencies declared before it"
                } else {
                    "a string literal needs String.ofList, List.nil, List.cons, Char and Char.ofNat declared before it"
                });
            }
            let c = self.ci(r);
            if c.is_unsafe() || matches!(c.kind, CKind::Defn { safety: 2, .. }) {
                return Err("a literal expansion needs safe constants");
            }
            Ok(r)
        };
        row(0)?;
        let ty = row(if bytes { BYTE_ARRAY } else { 17 })?;
        let (wrap, elem, of_nat, array_mk, shape) = if bytes {
            row(ARRAY)?;
            // Read the constructor from the same block as ByteArray.
            // Its membership, type, safety and name are in bytes_expand_ok.
            let Some((_, _, [ctor], _)) = self.ind_info(ty) else {
                return Err("a byte array literal needs a single ByteArray constructor");
            };
            let mk = self.row_of(*ctor);
            if mk == NONE || !self.visible(mk) {
                return Err("missing ByteArray constructor");
            }
            (
                mk,
                UINT8,
                UINT8_OF_NAT,
                Some(row(ARRAY_MK)?),
                self.env.known.bytes_expand_ok,
            )
        } else {
            (row(18)?, 22, 23, None, self.env.known.string_expand_ok)
        };
        let seq = Seq {
            ty,
            list: row(19)?,
            nil: row(20)?,
            cons: row(21)?,
            elem: row(elem)?,
            of_nat: row(of_nat)?,
            wrap,
            array_mk,
        };
        if !shape {
            return Err(if bytes {
                "invalid type or constructors for a byte array literal"
            } else {
                "String.ofList, List.nil, List.cons, Char and Char.ofNat are not the built-ins a string literal needs"
            });
        }
        Ok(seq)
    }

    pub(super) fn lit_type(&mut self, kind: u8) -> R<V> {
        let row = if kind == NAT {
            let r = self.kvis(0);
            if r == NONE {
                return reject("unknown constant Nat (the type of a literal)");
            }
            self.check_safety(r)?;
            if !self.env.known.nat_ok {
                return reject("Nat is not the built-in inductive type a literal needs");
            }
            r
        } else {
            match self.seq_consts(kind == BYTES) {
                Ok(c) => c.ty,
                Err(why) => return reject(why),
            }
        };
        self.mk_const(row, LL_EMPTY)
    }

    pub(super) fn wrap_list(&mut self, c: Seq, list: V) -> R<V> {
        let arg = if let Some(row) = c.array_mk {
            let l0 = self.ll_intern(&[ZERO]);
            let array = self.mk_const(row, l0)?;
            let elem = self.mk_const(c.elem, LL_EMPTY)?;
            self.mk_app(array, &[elem, list])?
        } else {
            list
        };
        let f = self.mk_const(c.wrap, LL_EMPTY)?;
        self.apply(f, arg)
    }

    fn expand_codes(&mut self, c: Seq, reversed: impl Iterator<Item = u32>) -> R<V> {
        let l0 = self.ll_intern(&[ZERO]);
        let elem = self.mk_const(c.elem, LL_EMPTY)?;
        let nil = self.mk_const(c.nil, l0)?;
        let cons = self.mk_const(c.cons, l0)?;
        let of_nat = self.mk_const(c.of_nat, LL_EMPTY)?;
        let mut acc = self.apply(nil, elem)?;
        for code in reversed {
            let n = self.mk_nat(code.into())?;
            let x = self.apply(of_nat, n)?;
            acc = self.mk_app(cons, &[elem, x, acc])?;
        }
        self.wrap_list(c, acc)
    }

    pub(super) fn seq_expand(&mut self, i: u32) -> R<V> {
        let c = match self.seq_consts(matches!(self.lit(i), LitVal::Bytes(_))) {
            Ok(c) => c,
            Err(why) => return reject(why),
        };
        match self.lit(i).clone() {
            LitVal::Str(s) => self.expand_codes(c, s.chars().rev().map(u32::from)),
            LitVal::Bytes(b) => self.expand_codes(c, b.iter().rev().copied().map(u32::from)),
            LitVal::Nat(_) => unreachable!(),
        }
    }

    pub(super) fn reduce_bytes(&mut self, code: u8, spine: u32) -> R<Option<V>> {
        let Some(args) = self.app_args(spine) else {
            return Ok(None);
        };
        let (a, idx) = match (code, args) {
            (BYTE_SIZE, &[a]) => (a, None),
            (BYTE_GET, &[a, i]) => (a, Some(i)),
            _ => return Ok(None),
        };
        let a = self.whnf(a)?;
        let Val::Lit(j) = self.val(a) else { return Ok(None) };
        if !matches!(self.lit(j), LitVal::Bytes(_)) {
            return Ok(None);
        }
        let idx = idx.map(|i| self.whnf(i)).transpose()?;
        let LitVal::Bytes(bytes) = self.lit(j) else {
            unreachable!()
        };
        let result = if let Some(i) = idx {
            let Some(n) = self.nat_ref(i) else { return Ok(None) };
            // A Nat too large for usize is out of bounds, not truncated.
            let i = n.to_u64().and_then(|i| usize::try_from(i).ok());
            i.and_then(|i| bytes.get(i)).copied().unwrap_or(0) as usize
        } else {
            bytes.len()
        };
        Ok(Some(self.mk_nat(result.into())?))
    }
}
