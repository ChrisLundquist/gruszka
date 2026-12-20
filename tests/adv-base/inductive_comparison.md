# Comparing applications of one inductive family

These synthetic exports declare an empty family `I (h : P) : A → Type`,
with two proofs `p q : P` and independent constants `a b : A`. A
comparison can ignore the proof argument, but still needs the same
universe instantiation and convertible indices. The last declaration
is `probe` in every file.

- In `inductive_reuse`, an argument of type `I p a` is used twice.
  First it is checked against `I q a`. The second use has the same
  expected type in the good case and `I q b` in the bad case.
- In `inductive_levels`, the family has an extra universe parameter
  that does not occur in its type. Its two occurrences must still agree
  at that parameter. The bad case uses levels 0 and 1.
- In `inductive_erased`, an index reduces to `a` by discarding the
  argument of a constant function. That argument must have type `A`.
  The bad case passes the proof `p` instead.
