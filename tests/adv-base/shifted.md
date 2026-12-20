# Shifted terms in a proof block

Each pair ends in a theorem named `probe`. Its premise repeats the
same expression under five different numbers of unused let binders.
This gives the shifted inference table an opportunity to save work
before the checker reaches the proof.

In the proof, `x` is bound to `a`. Four copies of `take a (mk x)`
appear under successively more let binders. Here `a` and `b` are
distinct constants of type `A`, `mk x` has type `P x`, and `take a`
expects an argument of type `P a`.

- In `shifted_proof_binding` the bad copy inserts a binding of `b`
  without adjusting the index of `x`. The same syntax now refers to a
  different value. The premise uses a chain of twelve applications.
- In `shifted_proof_index` the bad copy replaces `take a` with `take b`
  while keeping the captured value. A match on the used environment
  alone would miss the change. The shorter premise uses eight
  applications so the cost of checking the proof can overtake the
  work saved in the premise.

Both good files must pass. Both bad files must reject at `probe`.
