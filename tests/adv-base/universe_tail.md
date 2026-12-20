# A parameter in the last universe argument

The type constructor `T` takes two universe levels. The axiom
`value.{u}` has type `T.{1, imax 1 (max u 1)}`. Both versions of
`probe` use `value.{v}` with `u` and `v` independently declared.

- `good_universe_tail` expects the type with `v`. It must pass.
- `bad_universe_tail` expects the original type with `u`. It must
  reject at `probe`. For instance, with `u = 0` and `v = 2`, the
  second arguments to `T` are 1 and 2.

A shortcut that decides whether to substitute levels must inspect
the last universe argument and both operands of `imax` and `max`.
