# Reusing a checked application prefix in a proof

The theorem `probe` checks three uses of the same expression
`use x p`, where `use : (x : A) → P x → Q` and `p : P a`.
Each use binds `x` outside 126 identical lets, so the shared
prefix `use #126` reads the first slot beyond the two exact
63-bit masks. All newer slots agree.

The three bindings are `a`, `first` and `last`. Both definitions
reduce to `a` in the good file. The bad file changes only the value
of `last` to a distinct axiom `b`. The earlier comparisons succeed,
but the final argument now needs a proof of `P b`. The checker must
reject `probe` even if it cached the prefix at an earlier binding.
