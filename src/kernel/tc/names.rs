//! Proposal 2 (milestone 5): term names on demand in heavy declarations.
//!
//! The name of a value is the substituted term it stands for, unreduced,
//! as an id in a per-declaration hash-consed table of name nodes (exact:
//! equal ids are equal terms, never a hash taken as identity). Bound
//! variables of the term's own binders are de Bruijn indices; a variable
//! bound by the environment is its entry's name; free variables are their
//! ids; constants carry their instantiated level lists, sorts their
//! instantiated levels. Closed MAIN terms are leaves (term, level
//! substitution); `infer` closures are opaque leaves (the value id).
//! Two values with one name stand for one term, so a result found for one
//! (whnf, whnf_core, an unfolding, a type, an equality) holds for the
//! other. Names are only computed after a per-value memo miss, and only
//! once the declaration is past a work threshold; a name that would take
//! more than a node budget is not made (the plain path runs).
use super::*;

/// names kept across declarations up to this many nodes
const PNAMES_CAP: usize = 1 << 21;
const T_BV: u8 = 0;
const T_CONST: u8 = 1;
const T_SORT: u8 = 2;
const T_APP: u8 = 3;
const T_LAM: u8 = 4;
const T_PI: u8 = 5;
const T_LET: u8 = 6;
const T_LETTV: u8 = 7;
const T_PROJ: u8 = 8;
const T_PJ: u8 = 9;
const T_LIT: u8 = 10;
const T_NAT: u8 = 11;
const T_MAIN: u8 = 12;
const T_FV: u8 = 13;
const T_VAL: u8 = 14;

type TermKey = (u64, u64);

#[derive(Clone, Copy, Default)]
struct TermSlot {
    key: TermKey,
    id: u32,
    epoch: u32,
}

/// A memo of successful term walks, separate from the table that owns
/// the names. Large declarations can fill and clear a half-million-entry
/// map many times. Here a miss replaces only one slot. Every hit checks
/// the whole key, including the environment and binder depth.
#[derive(Default)]
pub(super) struct TermMemo {
    slots: Vec<TermSlot>,
    epoch: u32,
}

impl TermMemo {
    const BITS: u32 = 16; // 1.5 MiB per worker on first use

    #[inline(always)]
    fn index(key: TermKey) -> usize {
        // Stagger (term, environment) and (levels, depth) before the
        // multiply. Take the high bits directly so that varying levels
        // alone can reach more than eight slots. Hits check both words.
        let mixed = key.0 ^ key.1.rotate_left(13);
        (mixed.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - Self::BITS)) as usize
    }

    #[inline(always)]
    fn get(&self, key: &TermKey) -> Option<u32> {
        let slot = self.slots.get(Self::index(*key))?;
        (slot.epoch == self.epoch && slot.key == *key).then_some(slot.id)
    }

    #[inline(always)]
    fn insert(&mut self, key: TermKey, id: u32) {
        if self.slots.is_empty() {
            self.slots = vec![TermSlot::default(); 1 << Self::BITS];
            self.epoch = 1;
        }
        self.slots[Self::index(key)] = TermSlot { key, id, epoch: self.epoch };
    }

    fn clear(&mut self) {
        // Zero always denotes an empty slot, including after wrap.
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill(TermSlot::default());
            self.epoch = 1;
        }
    }

    pub(super) fn contains_key(&self, key: &TermKey) -> bool {
        self.get(key).is_some()
    }

    /// A rollback can see the log entry for a key already evicted.
    /// In that case the replacement belongs to a different write.
    pub(super) fn remove(&mut self, key: &TermKey) {
        if self.contains_key(key) {
            self.slots[Self::index(*key)].epoch = 0;
        }
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &TermKey> {
        self.slots.iter().filter(|s| s.epoch == self.epoch).map(|s| &s.key)
    }
}

/// 512 KiB per worker that names applications or closed MAIN terms.
const NODE_SLOTS: usize = 1 << 15;

#[derive(Default)]
pub struct Names {
    /// (a, tag << 28 | b) -> id. Keep all 32 bits of a, in particular
    /// the MAIN term index. Both tables draw ids from the same flags vector.
    nodes: FxHashMap<(u32, u32), u32>,
    wide_nodes: FxHashMap<(u8, u32, u32), u32>,
    /// (tag, a, b, id) from either table. Zero is neither cached tag.
    hot_nodes: Vec<[u32; 4]>,
    /// value -> name (NONE: over budget or past half the stack once; not
    /// retried, milestone 45)
    pub(super) of_val: FxHashMap<V, u32>,
    /// (term, env, ls, depth) -> name
    pub(super) of_term: TermMemo,
    pub whnf: FxHashMap<u32, V>,
    pub core: FxHashMap<u64, V>,
    pub unfold: FxHashMap<u32, V>,
    /// name key -> (type, ticks the inference took)
    pub infer: FxHashMap<u64, (V, u32)>,
    /// milestone 31: the inference site's cost model in this declaration:
    /// calls, name nodes walked, ticks the hits saved
    pub icalls: u64,
    /// milestone 32: ticks into the declaration when the site went off
    /// (0: on); it is tried again on a fresh sample at twice that
    pub ioff: u32,
    pub ispent: u64,
    pub isaved: u64,
    pub eq: FxHashMap<u64, bool>,
    pub fuel: u32,
    pub hits: [u64; 6],
    pub nones: u64,
    /// feature `cnt`: (name, level-parameter list) of the open check-mode
    /// inferences missed in this declaration / this session
    #[cfg(feature = "cnt")]
    pub cnt_decl: FxHashMap<u64, u32>,
    #[cfg(feature = "cnt")]
    pub cnt_sess: FxHashMap<u64, u32>,
    /// feature `cnt`: shift-free shape keys of open misses (decl / session)
    /// -> (term, env, lo); the shape memo (term, cut) -> (hash, lo)
    #[cfg(feature = "cnt")]
    pub sh_decl: FxHashMap<u64, (u32, u32, u32)>,
    #[cfg(feature = "cnt")]
    pub sh_sess: FxHashMap<u64, (u32, u32, u32)>,
    #[cfg(feature = "cnt")]
    pub sh_memo: FxHashMap<u64, (u64, u32)>,
    #[cfg(feature = "cnt")]
    pub sh_budget: u32,
    #[cfg(feature = "cnt")]
    pub sh_main: FxHashMap<u64, (u64, u32)>,
    #[cfg(feature = "cnt")]
    pub sh_nodes: u64,
    #[cfg(feature = "cnt")]
    pub sh_main_nodes: u64,
    pub calls: u64,
    pub made: u64,
    /// milestone 8: per node, 1 when it holds a free variable or an opaque
    /// value leaf (meaningful in its declaration only)
    flags: Vec<u8>,
    /// closed name pair -> (declaration << 1 | outcome), kept across
    /// declarations with the node table
    pub peq: FxHashMap<u64, u64>,
    /// head pairs of the kept pairs (see `Worker::head_pair`)
    pub peq_heads: FxHashSet<u64>,
    /// literals that are not small Nats, by content
    plits_n: FxHashMap<BigUint, u32>,
    plits_s: FxHashMap<Box<str>, u32>,
    #[cfg(feature = "cnt")]
    plits_h: FxHashMap<u64, u32>,
    pub phits: u64,
    pub pstored: u64,
    pub pflushes: u64,
    /// names were made in this declaration (its tables need a reset)
    pub dirty: bool,
}

impl Names {
    /// Milestone 37: bytes held by the tables (room included)
    pub fn held_bytes(&self) -> usize {
        fn h<K, W>(m: &FxHashMap<K, W>) -> usize {
            m.capacity() * (std::mem::size_of::<(K, W)>() + 1)
        }
        h(&self.nodes) + h(&self.wide_nodes) + h(&self.of_val) + h(&self.whnf) + h(&self.core) + h(&self.unfold)
            + self.hot_nodes.capacity() * std::mem::size_of::<[u32; 4]>()
            + h(&self.infer) + h(&self.eq) + self.flags.capacity() + h(&self.peq)
            + self.of_term.slots.capacity() * std::mem::size_of::<TermSlot>()
            + self.peq_heads.capacity() * 9 + h(&self.plits_n) + h(&self.plits_s)
            + self.plits_n.keys().map(|n| (n.bits() / 8) as usize).sum::<usize>()
    }
    /// Empties the tables for the next declaration. Their room is kept (a
    /// heavy declaration tends to follow another) up to `KEEP` entries each.
    pub fn reset(&mut self) {
        const KEEP: usize = 1 << 18;
        fn clr<K, W>(m: &mut FxHashMap<K, W>) {
            // a few names made in a light declaration must not cost a sweep
            // of the room a heavy one left
            if m.capacity() > 2 * KEEP || (m.capacity() > 1024 && m.len() < m.capacity() / 16) {
                *m = FxHashMap::default();
            } else {
                m.clear();
            }
        }
        if self.flags.len() > super::capped(PNAMES_CAP) {
            self.flush_persistent();
        }
        clr(&mut self.of_val);
        self.of_term.clear();
        clr(&mut self.whnf);
        clr(&mut self.core);
        clr(&mut self.unfold);
        clr(&mut self.infer);
        clr(&mut self.eq);
        #[cfg(feature = "cnt")]
        self.cnt_decl.clear();
        #[cfg(feature = "cnt")]
        self.sh_decl.clear();
        self.dirty = false;
        self.icalls = 0;
        self.ioff = 0;
        self.ispent = 0;
        self.isaved = 0;
        self.fuel = 0;
        self.hits = [0; 6];
        self.nones = 0;
        self.calls = 0;
        self.made = 0;
    }
    /// Empties the node table and every fact keyed by its nodes.
    pub fn flush_persistent(&mut self) {
        if self.flags.is_empty() && self.peq.is_empty() && self.peq_heads.is_empty() {
            return;
        }
        self.nodes = FxHashMap::default();
        self.wide_nodes = FxHashMap::default();
        self.hot_nodes.fill([0; 4]);
        #[cfg(feature = "cnt")]
        self.cnt_sess.clear();
        self.flags = Vec::new();
        self.peq = FxHashMap::default();
        self.peq_heads = FxHashSet::default();
        self.plits_n = FxHashMap::default();
        self.plits_s = FxHashMap::default();
        #[cfg(feature = "cnt")]
        {
            self.plits_h = FxHashMap::default();
        }
        self.pflushes += 1;
    }
    /// Applications and closed MAIN terms repeatedly name the same few
    /// nodes while walking different environments. This slot only saves
    /// a lookup. The persistent table still assigns every id and flag.
    #[inline]
    fn node(&mut self, tag: u8, a: u32, b: u32) -> u32 {
        if !matches!(tag, T_APP | T_MAIN) {
            return self.intern_node(tag, a, b);
        }
        if self.hot_nodes.is_empty() {
            self.hot_nodes = vec![[0; 4]; NODE_SLOTS];
        }
        let i = (hmix((a as u64) << 32, b as u64) >> 15) as usize & (NODE_SLOTS - 1);
        let [kind, x, y, id] = self.hot_nodes[i];
        if kind == tag as u32 && x == a && y == b {
            return id;
        }
        let id = self.intern_node(tag, a, b);
        self.hot_nodes[i] = [tag as u32, a, b, id];
        id
    }

    #[inline(never)]
    fn intern_node(&mut self, tag: u8, a: u32, b: u32) -> u32 {
        let n = self.flags.len() as u32;
        // A 12-byte entry instead of 16 for the usual case. Never mask off
        // high bits: e.g. a Nat literal can use the full pair of words.
        let r = if tag < 16 && b < 1 << 28 {
            *self.nodes.entry((a, (tag as u32) << 28 | b)).or_insert(n)
        } else {
            *self.wide_nodes.entry((tag, a, b)).or_insert(n)
        };
        if r == n {
            let f = match tag {
                T_FV | T_VAL => 1,
                T_APP | T_PROJ | T_LET | T_LETTV | T_LAM | T_PI => self.flags[a as usize] | self.flags[b as usize],
                _ => 0,
            };
            self.flags.push(f);
        }
        r
    }

    /// Does the name mean the same term in every declaration (no free
    /// variable, no opaque value leaf)?
    pub fn closed(&self, n: u32) -> bool {
        self.flags[n as usize] == 0
    }
}

impl Worker {
    /// Is proposal 2 on for this point of the declaration?
    #[inline(always)]
    pub(super) fn p2(&mut self) -> bool {
        if self.p2_on {
            return true;
        }
        if (self.vals.len() as u64).saturating_sub(self.p2_vals0) >= P2_VALUES || self.stats.unfolds - self.p2_unfolds0 >= P2_UNFOLDS {
            self.p2_on = true;
        }
        self.p2_on
    }

    /// The name of value `v`, or None over the node budget.
    pub(super) fn name_v(&mut self, v: V) -> Option<u32> {
        self.nm.dirty = true;
        self.nm.fuel = 1 << 16;
        self.nm.calls += 1;
        let r = self.nv(v);
        if r != NONE {
            Some(r)
        } else {
            self.nm.nones += 1;
            None
        }
    }
    /// `name_t` within `fuel` name nodes.
    pub(super) fn name_t_f(&mut self, t: u32, env: u32, ls: u32, fuel: u32) -> Option<u32> {
        self.nm.dirty = true;
        self.nm.fuel = fuel;
        self.nm.calls += 1;
        let r = self.nt(t, env, ls, 0);
        if r != NONE {
            Some(r)
        } else {
            self.nm.nones += 1;
            None
        }
    }

    fn nv(&mut self, v: V) -> u32 {
        if let Some(&n) = self.nm.of_val.get(&v) {
            return n;
        }
        // milestone 42: one frame per level; past half the stack no name
        // (the plain path runs), as over the node budget
        if self.nm.fuel == 0 || self.stack_half() {
            return NONE;
        }
        self.nm.fuel -= 1;
        let n = match self.val(v) {
            Val::Thunk { term, env, ls } => self.nt(term, env, ls, 0),
            Val::Clo { term, env, ls } => self.nt(term, env, ls, 0),
            // milestone 36: with the rollback epoch (a value id is reused
            // after a region's rollback)
            Val::CloI { .. } => self.nm.node(T_VAL, v, self.reg_epoch),
            Val::Sort(l) => self.nm.node(T_SORT, l, 0),
            Val::Lit(i) => self.nm_lit(i),
            Val::Neu { head, spine } => {
                let mut h = match head {
                    Head::Const(r, l) => {
                        let c = self.canon_of_row(r);
                        self.nm.node(T_CONST, c, l)
                    }
                    Head::FVar(i) => self.nm.node(T_FV, i, 0),
                    Head::Stuck(x) => self.nv(x),
                };
                if h != NONE {
                    let elims: SmallVec16 = SmallVec16::from_slice(self.sp.args(spine));
                    for &e in elims.iter() {
                        if e & PROJ_BIT != 0 {
                            let (sname, idx) = self.projs[(e & !PROJ_BIT) as usize];
                            let pj = self.nm.node(T_PJ, sname, idx);
                            h = self.nm.node(T_PROJ, pj, h);
                        } else {
                            let a = self.nv(e);
                            if a == NONE {
                                h = NONE;
                                break;
                            }
                            h = self.nm.node(T_APP, h, a);
                        }
                    }
                }
                h
            }
        };
        if n != NONE {
            self.nm.of_val.insert(v, n);
            self.ulog(Undo::NmOfVal(v));
            self.nm.made += 1;
        } else {
            // milestone 45: over the budget or past half the stack (the
            // only ways to no name): not walked again. A list literal of
            // 913 K elements (CFSG's RG.chars) was walked to the budget or
            // the stack once per element compared. A value walked again
            // from a shallower stack might have had a name: only sharing
            // is lost, as over the budget
            self.nm.of_val.insert(v, NONE);
            self.ulog(Undo::NmOfVal(v));
        }
        n
    }

    fn nm_lit(&mut self, i: u32) -> u32 {
        match self.lit(i) {
            LitVal::Nat(n) => match n.to_u64() {
                Some(k) => self.nm.node(T_NAT, k as u32, (k >> 32) as u32),
                None => {
                    // milestone 59 (cnt, SK_WCNT): by a 64-bit hash of the
                    // content, not a copy (the counters name millions of
                    // results; an analysis build only)
                    #[cfg(feature = "cnt")]
                    if super::super::natcnt::won() {
                        let h = super::super::natcnt::chash(n);
                        let c = (1 << 30) + self.nm.plits_h.len();
                        let id = *self.nm.plits_h.entry(h).or_insert(c as u32);
                        return self.nm.node(T_LIT, id, 0);
                    }
                    // by content: a literal index means something else in
                    // another declaration's block
                    let n = n.clone();
                    let c = self.nm.plits_n.len() + self.nm.plits_s.len();
                    let id = *self.nm.plits_n.entry(n).or_insert(c as u32);
                    self.nm.node(T_LIT, id, 0)
                }
            },
            LitVal::Str(s) => {
                let s = s.clone();
                let c = self.nm.plits_n.len() + self.nm.plits_s.len();
                let id = *self.nm.plits_s.entry(s).or_insert(c as u32);
                self.nm.node(T_LIT, id, 0)
            }
        }
    }

    fn nt(&mut self, t: u32, env: u32, ls: u32, depth: u32) -> u32 {
        let r = self.trng(t);
        if r == 0 && t < self.m {
            return self.nm.node(T_MAIN, t, ls);
        }
        // a term with no variable bound by the environment: its name does
        // not depend on the environment or on the depth (all its variables
        // are its own binders' de Bruijn indices)
        let (env, depth) = if r <= depth { (EMPTY, 1 << 30) } else { (env, depth) };
        let key = (((t as u64) << 32) | env as u64, ((ls as u64) << 32) | depth as u64);
        if let Some(n) = self.nm.of_term.get(&key) {
            return n;
        }
        if self.nm.fuel == 0 || self.stack_half() {
            return NONE;
        }
        self.nm.fuel -= 1;
        let n = match self.tk(t) {
            BVAR => {
                let i = self.ta(t);
                if i < depth {
                    self.nm.node(T_BV, i, 0)
                } else {
                    match self.env_get(env, i - depth) {
                        Ok(x) => self.nv(x),
                        Err(_) => NONE,
                    }
                }
            }
            CONST => {
                let c = self.env.canon(self.ta(t));
                let l = self.const_ll(t, ls);
                self.nm.node(T_CONST, c, l)
            }
            SORT => {
                let l = self.lsub(self.ta(t), ls);
                self.nm.node(T_SORT, l, 0)
            }
            NAT | STR => self.nm_lit(self.ta(t)),
            APP => {
                let f = self.nt(self.ta(t), env, ls, depth);
                let a = if f == NONE { NONE } else { self.nt(self.tb(t), env, ls, depth) };
                if a == NONE { NONE } else { self.nm.node(T_APP, f, a) }
            }
            PROJ => {
                let s = self.nt(self.ta(t), env, ls, depth);
                if s == NONE {
                    NONE
                } else {
                    let pj = self.nm.node(T_PJ, self.proj_name(t), self.tb(t));
                    self.nm.node(T_PROJ, pj, s)
                }
            }
            LET => {
                let a = self.nt(self.ta(t), env, ls, depth);
                let b = if a == NONE { NONE } else { self.nt(self.tb(t), env, ls, depth) };
                let c = if b == NONE { NONE } else { self.nt(self.let_body(t), env, ls, depth + 1) };
                if c == NONE {
                    NONE
                } else {
                    let tv = self.nm.node(T_LETTV, a, b);
                    self.nm.node(T_LET, tv, c)
                }
            }
            k => {
                let a = self.nt(self.ta(t), env, ls, depth);
                let b = if a == NONE { NONE } else { self.nt(self.tb(t), env, ls, depth + 1) };
                if b == NONE { NONE } else { self.nm.node(if is_lam(k) { T_LAM } else { T_PI }, a, b) }
            }
        };
        if n != NONE {
            self.nm.of_term.insert(key, n);
            self.ulog(Undo::NmOfTerm(key));
        }
        n
    }
}

#[cfg(test)]
mod term_memo_tests {
    use super::*;

    // Vary one component at a time. There are more keys than slots,
    // so each component must produce a collision, even if the mixer changes.
    fn colliding_keys(field: usize) -> (TermKey, TermKey) {
        let mut seen = vec![None; 1 << TermMemo::BITS];
        for i in 0..=1 << TermMemo::BITS {
            let mut parts = [7u32, 2, 3, 5];
            parts[field] = i;
            let [term, env, levels, depth] = parts;
            let key = ((term as u64) << 32 | env as u64, (levels as u64) << 32 | depth as u64);
            if let Some(old) = seen[TermMemo::index(key)].replace(key) {
                return (old, key);
            }
        }
        unreachable!()
    }

    #[test]
    fn level_substitutions_spread_across_term_slots() {
        // The final rotation in the old two-round mixer let only three
        // bits of the level substitution affect the slot, even with a
        // 65,536-entry table. Check distribution without fixing the hash.
        let mut slots = FxHashSet::default();
        for ls in 0..1024u64 {
            let key = ((7 << 32) | 2, (ls << 32) | 5);
            slots.insert(TermMemo::index(key));
        }
        assert!(slots.len() >= 512, "only {} slots", slots.len());
    }

    #[test]
    fn every_term_key_component_matters_on_collision_and_rollback() {
        let mut memo = TermMemo::default();
        for field in 0..4 {
            let (key, other) = colliding_keys(field);
            memo.insert(key, 0);
            assert_eq!(memo.get(&key), Some(0));
            assert_eq!(memo.get(&other), None, "field {field}");
            memo.insert(other, 11);
            // The log can mention an evicted key before its replacement.
            memo.remove(&key);
            assert_eq!(memo.get(&key), None);
            assert_eq!(memo.get(&other), Some(11));
            assert!(memo.keys().copied().eq([other]));
            memo.remove(&other);
            assert_eq!(memo.get(&other), None);
        }
    }

    #[test]
    fn declaration_reset_and_epoch_wrap_hide_old_term_ids() {
        let mut nm = Names::default();
        let key = (0, 0);
        assert_eq!(nm.of_term.get(&key), None);
        nm.of_term.insert(key, 0);
        nm.reset();
        assert_eq!(nm.of_term.get(&key), None);
        nm.of_term.epoch = u32::MAX;
        nm.reset();
        assert_eq!(nm.of_term.get(&key), None);
        assert!(nm.of_term.keys().next().is_none());
        nm.of_term.insert(key, 99);
        assert_eq!(nm.of_term.get(&key), Some(99));
    }
}

#[cfg(test)]
mod node_tests {
    use super::*;

    #[test]
    fn cached_names_check_tags_and_keep_the_original_flags() {
        let mut nm = Names::default();
        let v = nm.node(T_FV, 0, 0);
        assert!(nm.hot_nodes.is_empty());
        // Identical payloads select the same slot, but name different nodes.
        let app = nm.node(T_APP, v, v);
        let main = nm.node(T_MAIN, v, v);
        assert_ne!(main, app);
        assert!(nm.closed(main));
        assert!(!nm.closed(app));
        for _ in 0..2 {
            assert_eq!(nm.node(T_APP, v, v), app);
        }
        nm.reset();
        assert_eq!(nm.node(T_MAIN, v, v), main);
        assert_eq!(nm.nodes.len(), 3);
        assert_eq!(nm.flags.len(), 3);
    }

    #[test]
    fn narrow_and_wide_nodes_share_ids_without_aliasing() {
        let mut nm = Names::default();
        let a = u32::MAX;
        // The wide Nat has the same low 28 bits as the narrow one. Its
        // high bit would overlap the low bit of T_NAT if packed.
        let lo = (1 << 28) - 1;
        let hi = (1 << 28) | lo;
        assert_eq!(nm.node(T_NAT, a, lo), 0);
        assert_eq!(nm.node(T_NAT, a, hi), 1);
        assert_eq!(nm.node(T_NAT, a, u32::MAX), 2);
        assert_eq!(nm.node(T_MAIN, a, lo), 3);
        assert_eq!(nm.node(T_MAIN, a, hi), 4);
        let v = nm.node(T_FV, 0, 0);
        assert_eq!(v, 5);
        let app = nm.node(T_APP, v, 1);
        assert!(!nm.closed(app));
        assert!(nm.closed(1));
        assert_eq!(nm.nodes.len() + nm.wide_nodes.len(), nm.flags.len());
        nm.reset();
        assert_eq!(nm.node(T_NAT, a, hi), 1);
        assert_eq!(nm.node(T_MAIN, a, hi), 4);
        assert_eq!(nm.node(T_NAT, a, lo), 0);
    }

    #[test]
    fn flush_forgets_even_a_wide_only_table() {
        let mut nm = Names::default();
        assert_eq!(nm.node(T_MAIN, 42, 1 << 28), 0);
        assert!(nm.nodes.is_empty());
        nm.flush_persistent();
        assert_eq!(nm.node(T_FV, 1, 0), 0);
        let leaf = nm.node(T_MAIN, 42, 1 << 28);
        assert_eq!(leaf, 1);
        assert!(nm.closed(leaf));
    }

    #[test]
    fn same_tag_collisions_check_both_operands() {
        // More distinct nodes than slots guarantees collisions. First vary
        // only the MAIN term, then only the argument of a fixed function.
        let mut nm = Names::default();
        for i in 0..=NODE_SLOTS as u32 {
            assert_eq!(nm.node(T_MAIN, i, 0), i);
        }
        let f = nm.node(T_FV, 0, 0);
        for i in 0..=NODE_SLOTS as u32 {
            let app = nm.node(T_APP, f, i);
            assert_eq!(app, f + 1 + i);
            assert!(!nm.closed(app));
        }
        for i in (0..=NODE_SLOTS as u32).rev() {
            assert_eq!(nm.node(T_MAIN, i, 0), i);
            assert_eq!(nm.node(T_APP, f, i), f + 1 + i);
        }
    }

    #[test]
    fn persistent_flush_forgets_cached_ids() {
        let mut nm = Names::default();
        assert_eq!(nm.node(T_MAIN, 42, 0), 0);
        nm.flush_persistent();
        assert_eq!(nm.node(T_FV, 1, 0), 0);
        let leaf = nm.node(T_MAIN, 42, 0);
        assert_eq!(leaf, 1);
        assert!(nm.closed(leaf));
    }
}
