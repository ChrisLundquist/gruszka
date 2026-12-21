//! Spines as slices (milestone 12). A neutral value's eliminations
//! (arguments and projections, first applied first) are one run of words.
//! Non-empty neutrals are indexed here by their head and elims unless
//! the value slot after a binary application’s youngest argument holds
//! that application (see Worker::neu_spine). In either case equal heads
//! and elims give one value id. Each spine belongs to its neutral value.

use super::{Head, V, Val};

pub const EMPTY: u32 = u32::MAX;
const PROJ_BIT: u32 = 0x8000_0000;
const LEN_MASK: u32 = (1 << 28) - 1;
/// a projection among the elims
pub const F_PROJ: u32 = 1 << 28;
/// `F_FV` is known (an argument has a free variable)
pub const F_FV_KNOWN: u32 = 1 << 29;
pub const F_FV: u32 = 1 << 30;
const FREE: (u32, u32) = (0, EMPTY);
/// room of a worker's spine words (16 GiB of address space)
pub const SPINE_WORDS: usize = 1 << 32;

#[derive(Default)]
pub struct Spines {
    /// per spine: a header (length | flags) followed by its elims
    d: super::super::env::Slab<u32>,
    first: Table,
    later: Vec<Table>,
    /// Moving entries in any table invalidates rollback by slot.
    pub grows: u32,
}

// Keep the common small session in one table. Beyond it use a
// separate table for each range of argument ids.
const FIRST: usize = 1 << 16;
const GROUP_BITS: u32 = 13;

#[derive(Default)]
struct Table {
    /// neutral values by head and elims; open addressing with linear
    /// probing: (hash tag, value id). Milestone 56: the tag is the hash's
    /// high word, whose top `bits` bits are the entry's home slot (`home`),
    /// so growing, rebuilding and deleting move entries without reading
    /// their values and spines.
    tab: Vec<(u32, u32)>,
    n: usize,
    limit: usize,
    bits: u32,
    /// slots written since the table was last empty (see `mark`)
    dirty: Vec<u32>,
    dirty_over: bool,
}

#[inline(always)]
fn mix(h: u64, x: u32) -> u64 {
    (h.rotate_left(5) ^ x as u64).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95)
}

#[inline(always)]
fn mix64(h: u64, x: u64) -> u64 {
    (h.rotate_left(23) ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

#[inline(always)]
fn head_words(h: Head) -> (u32, u32, u32) {
    match h {
        Head::FVar(i) => (4, i, 0),
        Head::Const(r, l) => (5, r, l),
        Head::Stuck(x) => (6, x, 0),
    }
}

/// The tag kept in an entry for hash `h` (milestone 56: its high word; the
/// home slot `h >> (64 - bits)` is the tag's top `bits` bits).
#[inline(always)]
fn tag_of(h: u64) -> u32 {
    (h >> 32) as u32
}

/// Where a missing neutral goes in the table (see `Spines::find`).
pub struct Slot {
    group: u32,
    index: usize,
    tag: u32,
}

impl Spines {
    /// Milestone 15: the header word of spine `s`, read without a bounds
    /// check. Invariant (S): a spine id other than EMPTY was returned by
    /// `make` in the current session (`d` only grows until `clear`, which
    /// happens at a session boundary with the value arena), and `make`
    /// writes the header and all `n` elims, so `s + 1 + n <= d.len()`.
    /// Debug builds assert it.
    #[inline(always)]
    fn head_word(&self, s: u32) -> u32 {
        debug_assert!((s as usize) < self.d.len(), "spine id {s} out of range ({})", self.d.len());
        // SAFETY: invariant (S)
        unsafe { *self.d.get_unchecked(s as usize) }
    }
    #[inline(always)]
    /// milestone 47: the spine table past seven eighths of its room
    pub fn over_soft(&self) -> bool {
        self.d.over_soft()
    }
    pub fn len(&self, s: u32) -> usize {
        if s == EMPTY { 0 } else { (self.head_word(s) & LEN_MASK) as usize }
    }
    #[inline(always)]
    pub fn args(&self, s: u32) -> &[u32] {
        if s == EMPTY {
            return &[];
        }
        let i = s as usize;
        let n = (self.head_word(s) & LEN_MASK) as usize;
        debug_assert!(i + 1 + n <= self.d.len());
        // SAFETY: invariant (S)
        unsafe { self.d.get_unchecked(i + 1..i + 1 + n) }
    }
    #[inline(always)]
    pub fn flags(&self, s: u32) -> u32 {
        if s == EMPTY { 0 } else { self.head_word(s) & !LEN_MASK }
    }
    #[inline(always)]
    pub fn set_flags(&mut self, s: u32, f: u32) {
        self.d[s as usize] |= f;
    }
    /// Milestone 19: the spine words in a reserved range (`Slab`).
    pub fn new(cap: usize) -> Spines {
        Spines { d: super::super::env::Slab::new(cap), ..Default::default() }
    }
    /// bytes held by entries (words and table slots in use)
    pub fn bytes(&self) -> usize {
        self.d.len() * 4 + self.tables().map(|t| t.n).sum::<usize>() * 16
    }
    /// milestone 37: bytes held (room included)
    pub fn held_bytes(&self) -> usize {
        self.d.held_bytes() + self.later.capacity() * std::mem::size_of::<Table>()
            + self.tables().map(|t| t.tab.capacity() * 8).sum::<usize>()
    }

    /// Release later tables at a session boundary. Keep at most `keep`
    /// bytes of room each for the spine arena and the first table.
    pub fn clear(&mut self, keep: usize) {
        self.d.clear();
        self.d.shrink(keep);
        self.later = Vec::new();
        self.first.clear(keep);
        self.grows = 0;
    }

    fn tables(&self) -> impl Iterator<Item = &Table> {
        std::iter::once(&self.first).chain(&self.later)
    }

    #[inline]
    fn table(&self, group: usize) -> &Table {
        if group == 0 { &self.first } else { &self.later[group - 1] }
    }

    #[inline]
    fn table_mut(&mut self, group: usize) -> &mut Table {
        if group == 0 { &mut self.first } else { &mut self.later[group - 1] }
    }
}

impl Table {
    #[inline]
    fn full(&self) -> bool {
        self.n >= self.limit
    }

    fn clear(&mut self, keep: usize) {
        let n = self.n;
        self.n = 0;
        let max = ((keep / 8).next_power_of_two() / 2).max(1 << 10);
        if self.tab.len() > max || (self.tab.len() > (1 << 16) && self.tab.len() > 16 * n) {
            let len = (n * 4).next_power_of_two().clamp(1 << 10, max);
            self.tab = vec![FREE; len];
            self.bits = len.trailing_zeros();
            self.limit = len / 2;
            self.reset_dirty();
        } else if n > 0 || !self.dirty.is_empty() || self.dirty_over {
            self.empty_slots();
        }
    }
    /// Session clear (L1D-miss map 11-28: filling whole tables at every
    /// session's end was 9.5% of Mathlib's L1D misses at 8 workers): the
    /// slots written since the table was last empty, while they are few;
    /// past an eighth of the table, `dirty_over` and a full fill as before.
    #[inline(always)]
    fn mark(&mut self, i: usize) {
        if !self.dirty_over {
            if self.dirty.len() * 8 < self.tab.len() {
                self.dirty.push(i as u32);
            } else {
                self.dirty_over = true;
            }
        }
    }
    fn reset_dirty(&mut self) {
        self.dirty.clear();
        self.dirty_over = false;
    }
    /// Empties every slot (a session's end), by the dirty list when it holds
    /// them all.
    fn empty_slots(&mut self) {
        if self.dirty_over {
            self.tab.fill(FREE);
        } else {
            for k in 0..self.dirty.len() {
                let i = self.dirty[k] as usize;
                self.tab[i] = FREE;
            }
        }
        self.reset_dirty();
        debug_assert!(self.tab.iter().all(|e| *e == FREE), "a slot written but not listed");
    }
}

impl Spines {
    /// SK_POISON: shift the next ids by one word.
    pub fn poison(&mut self) {
        self.d.push(0);
    }

    /// The head in one multiply, then the elims two words a multiply
    /// (base and extra as one run, so the split does not change the hash);
    /// an odd last word is paired with EMPTY, never an elim, so runs of
    /// different lengths differ without mixing the length in.
    #[inline]
    fn hash(&self, head: Head, s: u32, extra: &[u32]) -> u64 {
        let (k, a, b) = head_words(head);
        let mut h = ((((a as u64) << 32) | b as u64) ^ ((k as u64) << 61) ^ 0x2545_f491_4f6c_dd1d).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
        let w = |x: u32, y: u32| x as u64 | (y as u64) << 32;
        let bs = self.args(s);
        let mut i = 0;
        while i + 1 < bs.len() {
            h = mix64(h, w(bs[i], bs[i + 1]));
            i += 2;
        }
        let mut j = 0;
        if i < bs.len() {
            // one base word left: paired with the first extra one
            h = mix64(h, w(bs[i], if extra.is_empty() { EMPTY } else { extra[0] }));
            j = 1;
        }
        while j + 1 < extra.len() {
            h = mix64(h, w(extra[j], extra[j + 1]));
            j += 2;
        }
        if j < extra.len() {
            h = mix64(h, w(extra[j], EMPTY));
        }
        h
    }

    // The larger of the last two argument ids often belongs to the
    // current allocation range. It selects a table only. Compare the
    // complete key within that table, independent of the base split.
    #[inline]
    fn group(&self, base: u32, extra: &[u32]) -> usize {
        let id = match extra {
            [.., a, b] => *a.max(b),
            [b] => (*b).max(self.args(base).last().copied().unwrap_or(0)),
            [] => match self.args(base) {
                [.., a, b] => *a.max(b),
                [a] => *a,
                _ => 0,
            },
        };
        // A projection is not a value id. Leave its key in the first table.
        if id as usize >= FIRST && id & PROJ_BIT == 0 {
            1 + ((id as usize - FIRST) >> GROUP_BITS)
        } else {
            0
        }
    }

    #[cold]
    fn grow(&mut self, group: usize, vals: &[super::Rec]) {
        if group > self.later.len() {
            self.later.resize_with(group, Table::default);
        }
        // Allocating a table cannot invalidate another table's slots.
        if self.table(group).n != 0 {
            self.grows = self.grows.saturating_add(1);
        }
        self.table_mut(group).grow(group != 0);
        self.check_group(vals, group);
    }

    #[inline]
    fn check_group(&self, _vals: &[super::Rec], _group: usize) {
        #[cfg(debug_assertions)]
        for &(tag, v) in &self.table(_group).tab {
            if v != EMPTY {
                let Val::Neu { head, spine } = _vals[v as usize].v else { unreachable!() };
                assert_eq!(tag, tag_of(self.hash(head, spine, &[])));
                assert_eq!(self.group(spine, &[]), _group);
            }
        }
    }
}

impl Table {
    fn grow(&mut self, later: bool) {
        let old = std::mem::take(&mut self.tab);
        let span = 1 << GROUP_BITS;
        // Wait for a populated range before reserving a full table.
        // Later tables are released together at the session boundary.
        let len = if later && old.len() == span / 4 {
            2 * span
        } else {
            (old.len() * 2).max(1 << 10)
        };
        self.tab = vec![FREE; len];
        self.bits = len.trailing_zeros();
        self.limit = if later && len == 2 * span { len * 5 / 8 } else { len / 2 };
        self.reset_dirty();
        // Only the first table survives a session clear. On doubling
        // it already exceeds the dirty list budget.
        self.dirty_over = later || !old.is_empty();
        let mask = len - 1;
        // milestone 56: by the tags alone (a rehash read each entry's value
        // and spine: two cache misses per entry, 10-12% of the samples on
        // ch294002m0, sch0_4 and kE4Parse)
        for &(t, v) in old.iter().filter(|e| e.1 != EMPTY) {
            let mut j = self.home(t);
            while self.tab[j].1 != EMPTY {
                j = (j + 1) & mask;
            }
            self.tab[j] = (t, v);
        }
    }

    /// Milestone 56: the home slot of an entry with tag `t`: the hash's top
    /// `bits` bits, as `find` computes it (`bits` <= 32: one slot per two
    /// value ids at most, and value ids are below 2^32).
    #[inline(always)]
    fn home(&self, t: u32) -> usize {
        debug_assert!(self.bits >= 1 && self.bits <= 32);
        (t >> (32 - self.bits)) as usize
    }
}

impl Spines {
    /// The neutral value `head` applied to spine `base` (EMPTY: none) and
    /// then `extra` (not both empty): `Ok(value)` when it exists, else where
    /// to put it (`add`, with no other call in between).
    pub fn find(&mut self, vals: &[super::Rec], head: Head, base: u32, extra: &[u32]) -> Result<V, Slot> {
        // Before FIRST every live argument selects the first table.
        let group = if vals.len() <= FIRST { 0 } else { self.group(base, extra) };
        debug_assert_eq!(group, self.group(base, extra));
        if group > self.later.len() || self.table(group).full() {
            self.grow(group, vals);
        }
        let table = self.table(group);
        let bl = self.len(base);
        let n = bl + extra.len();
        let h = self.hash(head, base, extra);
        let tag = tag_of(h);
        let mask = table.tab.len() - 1;
        let mut j = (h >> (64 - table.bits)) as usize;
        loop {
            debug_assert!(j < table.tab.len());
            // SAFETY: j is masked by tab.len() - 1 (a power of two)
            let (t, v) = unsafe { *table.tab.get_unchecked(j) };
            if v == EMPTY {
                #[cfg(feature = "cnt")]
                loc::record(vals.len(), head, self.args(base), extra, false);
                return Err(Slot { group: group as u32, index: j, tag });
            }
            if t == tag {
                debug_assert!((v as usize) < vals.len());
                // SAFETY: the table holds value ids of this session (tc.rs
                // invariant (A)); it is emptied with the arena
                if let Val::Neu { head: h2, spine } = unsafe { vals.get_unchecked(v as usize).v } {
                    if h2 == head && self.len(spine) == n {
                        // word by word (short runs: no memcmp call)
                        let a = self.args(spine);
                        let b = self.args(base);
                        let mut same = true;
                        for k in 0..bl {
                            if a[k] != b[k] {
                                same = false;
                                break;
                            }
                        }
                        if same {
                            for k in 0..extra.len() {
                                if a[bl + k] != extra[k] {
                                    same = false;
                                    break;
                                }
                            }
                        }
                        if same {
                            #[cfg(feature = "cnt")]
                            loc::record(vals.len(), head, self.args(base), extra, true);
                            return Ok(v);
                        }
                    }
                }
            }
            j = (j + 1) & mask;
        }
    }

    /// A new spine: `base` followed by `extra`.
    pub fn make(&mut self, base: u32, extra: &[u32]) -> u32 {
        let bl = self.len(base);
        let n = bl + extra.len();
        let id = self.d.len();
        assert!(id + n + 1 < EMPTY as usize && n <= LEN_MASK as usize, "spine arena limit");
        let proj = (self.flags(base) & F_PROJ != 0) || extra.iter().any(|&e| e & PROJ_BIT != 0);
        self.d.push(n as u32 | if proj { F_PROJ } else { 0 });
        if bl > 0 {
            let b = base as usize + 1;
            self.d.extend_from_within(b..b + bl);
        }
        self.d.extend_from_slice(extra);
        id as u32
    }

    /// Records the new neutral value `v` at the slot `find` returned
    /// (returned: milestone 36 logs it).
    pub fn add(&mut self, slot: Slot, v: V) -> (u32, u32) {
        let t = self.table_mut(slot.group as usize);
        t.tab[slot.index] = (slot.tag, v);
        t.mark(slot.index);
        t.n += 1;
        (slot.group, slot.index as u32)
    }

    /// Milestone 36 (checks): the values in all tables.
    pub fn entries(&self) -> impl Iterator<Item = u32> + '_ {
        self.tables().flat_map(|t| &t.tab).filter(|e| e.1 != EMPTY).map(|e| e.1)
    }
    /// Milestone 36: words of the spine arena (a region's mark).
    pub fn words(&self) -> usize {
        self.d.len()
    }
    /// Milestone 36: the spines past word `n` go (a region's rollback; the
    /// table no longer holds their values: `unadd` or `rebuild_below`).
    pub fn truncate(&mut self, n: usize) {
        self.d.truncate(n);
    }
    /// Milestone 36: frees the slot `add` took. Undone in the reverse order
    /// of the adds, with no growth in between, linear probing returns to
    /// the exact table before them.
    pub fn unadd(&mut self, group: u32, slot: u32) {
        let t = self.table_mut(group as usize);
        debug_assert!(t.tab[slot as usize].1 != EMPTY);
        t.tab[slot as usize] = FREE;
        t.n -= 1;
    }
    /// Milestone 37: takes the neutral value `v` out of the table, if there
    /// (backward-shift deletion: later entries of its probe run move up, so
    /// the table is as if `v` had never been added). Moves slots: `grows`
    /// is bumped, so open regions do not undo by slot any more.
    pub fn remove_value(&mut self, vals: &[super::Rec], v: V) {
        let Val::Neu { head, spine } = vals[v as usize].v else { return };
        let group = self.group(spine, &[]);
        if group > self.later.len() || self.table(group).n == 0 {
            return;
        }
        let h = self.hash(head, spine, &[]);
        let table = self.table(group);
        let mask = table.tab.len() - 1;
        let mut i = (h >> (64 - table.bits)) as usize;
        loop {
            let e = table.tab[i].1;
            if e == EMPTY {
                return;
            }
            if e == v {
                break;
            }
            i = (i + 1) & mask;
        }
        self.grows = self.grows.saturating_add(1);
        self.table_mut(group).n -= 1;
        let mut k = i;
        loop {
            k = (k + 1) & mask;
            let table = self.table(group);
            let (t, x) = table.tab[k];
            if x == EMPTY {
                self.table_mut(group).tab[i] = FREE;
                return;
            }
            #[cfg(debug_assertions)]
            {
                let Val::Neu { head, spine } = vals[x as usize].v else { unreachable!() };
                assert_eq!(t, tag_of(self.hash(head, spine, &[])));
                assert_eq!(self.group(spine, &[]), group);
            }
            let home = table.home(t);
            // x may move to i unless its home lies cyclically in (i, k]
            if (k.wrapping_sub(home) & mask) >= (k.wrapping_sub(i) & mask) {
                let table = self.table_mut(group);
                table.tab[i] = (t, x);
                table.mark(i);
                i = k;
            }
        }
    }

    /// Milestone 36: remove values at or above a rollback mark.
    pub fn rebuild_below(&mut self, vals: &[super::Rec], vm: u32) {
        for group in 0..=self.later.len() {
            if self.table(group).n != 0 {
                self.table_mut(group).rebuild_below(vm);
                self.check_group(vals, group);
            }
        }
    }
}

impl Table {
    /// Milestone 36: the table with only the values below `vm` (after a
    /// growth inside a region: its slots moved).
    fn rebuild_below(&mut self, vm: u32) {
        let old = std::mem::take(&mut self.tab);
        let len = old.len().max(1 << 10);
        self.tab = vec![FREE; len];
        self.bits = len.trailing_zeros();
        self.reset_dirty();
        self.n = 0;
        let mask = len - 1;
        for &(t, v) in old.iter().filter(|e| e.1 != EMPTY && e.1 < vm) {
            let mut j = self.home(t);
            while self.tab[j].1 != EMPTY {
                j = (j + 1) & mask;
            }
            self.tab[j] = (t, v);
            self.mark(j);
            self.n += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Memo, Rec};

    #[test]
    fn a_miss_in_a_new_range_keeps_live_slots() {
        let mut sp = Spines::new(256);
        let mut vals = vec![Rec { v: Val::Sort(0), m: Memo::NEW }; FIRST];
        let h = Head::Const(1, 0);
        let edge = FIRST as u32;
        let args = [edge - 1, 0];
        let home = sp.find(&vals, h, EMPTY, &args).unwrap_err();
        let spine = sp.make(EMPTY, &args);
        vals.push(Rec { v: Val::Neu { head: h, spine }, m: Memo::NEW });
        let (group, slot) = sp.add(home, edge);
        let before = sp.grows;
        // A read-only probe may allocate the next table. All existing
        // indices still identify the same entries.
        assert!(sp.find(&vals, h, EMPTY, &[edge, 0]).is_err());
        assert_eq!(sp.grows, before);
        assert_eq!(sp.find(&vals, h, EMPTY, &args).ok(), Some(edge));
        sp.unadd(group, slot);
        assert!(sp.find(&vals, h, EMPTY, &args).is_err());
    }

    #[test]
    fn tables_follow_the_last_two_arguments_across_splits_and_removal() {
        let mut sp = Spines::new(1 << 16);
        let h = Head::Const(0, 0);
        let high = FIRST as u32;
        let empty = Rec { v: Val::Sort(0), m: Memo::NEW };
        let mut vals = vec![empty; 2 * high as usize + 3];
        let start = vals.len() as u32;
        let cases = [
            [high, 1, 2],
            [1, high, 2],
            [1, 2, high],
            [1, high, 2 * high],
            [1, 2 * high, PROJ_BIT | 1],
        ];
        let mut undo = Vec::new();
        for xs in &cases {
            let slot = sp.find(&vals, h, EMPTY, xs).unwrap_err();
            let spine = sp.make(EMPTY, xs);
            let id = vals.len() as u32;
            vals.push(Rec { v: Val::Neu { head: h, spine }, m: Memo::NEW });
            undo.push(sp.add(slot, id));
        }
        for (i, xs) in cases.iter().enumerate() {
            for k in 0..=xs.len() {
                let base = if k == 0 { EMPTY } else { sp.make(EMPTY, &xs[..k]) };
                assert_eq!(sp.find(&vals, h, base, &xs[k..]).ok(), Some(start + i as u32));
            }
        }
        let (group, slot) = undo.pop().unwrap();
        sp.unadd(group, slot);
        sp.remove_value(&vals, start + 1);
        sp.rebuild_below(&vals, start + 3);
        for (i, xs) in cases.iter().enumerate() {
            let expected = matches!(i, 0 | 2).then_some(start + i as u32);
            assert_eq!(sp.find(&vals, h, EMPTY, xs).ok(), expected);
        }
        sp.clear(1 << 20);
        assert!(sp.entries().next().is_none());
        for xs in cases {
            assert!(sp.find(&vals, h, EMPTY, &xs).is_err());
        }
    }

    #[test]
    fn growth_skips_dirty_slots_then_clears_and_reuses() {
        let mut sp = Spines::new(4096);
        let mut vals = Vec::new();
        for v in 0..513 {
            let head = Head::Const(v, 0);
            let slot = sp.find(&vals, head, EMPTY, &[0]).unwrap_err();
            let spine = sp.make(EMPTY, &[0]);
            vals.push(Rec { v: Val::Neu { head, spine }, m: Memo::NEW });
            sp.add(slot, v);
            if v == 0 {
                assert_eq!(sp.first.dirty.len(), 1);
            }
        }
        assert!(sp.first.dirty_over && sp.first.dirty.is_empty());
        assert_eq!(sp.find(&vals, Head::Const(42, 0), EMPTY, &[0]).ok(), Some(42));
        for v in 0..513 {
            sp.remove_value(&vals, v);
        }
        assert_eq!(sp.first.n, 0);
        assert!(sp.first.dirty_over && sp.first.dirty.is_empty());
        sp.clear(1 << 20);
        assert!(!sp.first.dirty_over && sp.entries().next().is_none());
        vals.clear();
        let head = Head::Const(42, 0);
        let slot = sp.find(&vals, head, EMPTY, &[1]).unwrap_err();
        let spine = sp.make(EMPTY, &[1]);
        vals.push(Rec { v: Val::Neu { head, spine }, m: Memo::NEW });
        sp.add(slot, 0);
        assert_eq!(sp.first.dirty.len(), 1);
        assert_eq!(sp.find(&vals, head, EMPTY, &[1]).ok(), Some(0));
        sp.clear(1 << 20);
        assert!(sp.entries().next().is_none());
    }
}

/// Milestone 58 (feature `cnt`): the census for a neutral table local to
/// the children. For each `Spines::find`: the distance `vals.len() - c`
/// from the youngest child value `c` (the arguments and a stuck head; a
/// projection is no value) to the value about to be made, as a log2
/// histogram, hits and new neutrals apart; and a simulation of buckets
/// `wtab[c >> k]` of `cap` entries (k = 3, 4: windows of 8 and 16 ids;
/// cap = 8, 16), filled by the new neutrals whose youngest child lies in
/// the last 2^15 values: how many find their bucket full. Buckets count
/// adds only (a region's rollback does not empty them: an upper bound on
/// the overflow); a new session (fewer values) empties them.
#[cfg(feature = "cnt")]
pub mod loc {
    use super::{Head, PROJ_BIT};
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    pub const WIN: usize = 1 << 15;
    pub const CFG: [(u32, u32); 4] = [(3, 8), (3, 16), (4, 8), (4, 16)];
    /// [hit, new][log2 bucket: 0 for d = 1, ..., 33]
    pub static HIST: [[AtomicU64; 34]; 2] = [const { [const { AtomicU64::new(0) }; 34] }; 2];
    /// [hit, new]: no child value
    pub static NOCHILD: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];
    /// [hit, new]: the youngest child within the last `WIN` values
    pub static INWIN: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];
    /// per `CFG`: new neutrals in the window whose bucket was full
    pub static OVER: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
    thread_local! {
        static SIM: std::cell::RefCell<(usize, Vec<rustc_hash::FxHashMap<u32, u32>>)> =
            std::cell::RefCell::new((0, vec![Default::default(); 4]));
    }
    #[inline(never)]
    pub fn record(nv: usize, head: Head, base: &[u32], extra: &[u32], hit: bool) {
        let mut c: Option<u32> = match head {
            Head::Stuck(x) => Some(x),
            _ => None,
        };
        for &e in base.iter().chain(extra) {
            if e & PROJ_BIT == 0 {
                c = Some(c.map_or(e, |m| m.max(e)));
            }
        }
        let h = !hit as usize;
        let Some(c) = c else {
            NOCHILD[h].fetch_add(1, Relaxed);
            return;
        };
        let d = nv.saturating_sub(c as usize).max(1);
        HIST[h][(usize::BITS - 1 - d.leading_zeros()) as usize].fetch_add(1, Relaxed);
        if d > WIN {
            return;
        }
        INWIN[h].fetch_add(1, Relaxed);
        SIM.with(|s| {
            let mut s = s.borrow_mut();
            if nv < s.0 {
                for m in s.1.iter_mut() {
                    m.clear();
                }
            }
            s.0 = nv;
            if hit {
                return;
            }
            for (i, &(k, cap)) in CFG.iter().enumerate() {
                let n = s.1[i].entry(c >> k).or_insert(0);
                if *n >= cap {
                    OVER[i].fetch_add(1, Relaxed);
                } else {
                    *n += 1;
                }
            }
        });
    }
    /// The census as `LOC` lines on stderr.
    pub fn report() {
        for (h, name) in ["hit", "new"].iter().enumerate() {
            let tot: u64 = HIST[h].iter().map(|x| x.load(Relaxed)).sum::<u64>() + NOCHILD[h].load(Relaxed);
            let line: Vec<String> = HIST[h].iter().enumerate().filter(|(_, x)| x.load(Relaxed) > 0).map(|(i, x)| format!("2^{i}:{}", x.load(Relaxed))).collect();
            eprintln!("LOC {name} total {tot} nochild {} inwin {} hist {}", NOCHILD[h].load(Relaxed), INWIN[h].load(Relaxed), line.join(" "));
        }
        let o: Vec<String> = CFG.iter().enumerate().map(|(i, &(k, cap))| format!("w{}c{}:{}", 1u32 << k, cap, OVER[i].load(Relaxed))).collect();
        eprintln!("LOC over {}", o.join(" "));
    }
}
