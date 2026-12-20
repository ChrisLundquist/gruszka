# A universe parameter under two lets

The type of `value.{u}` reduces to `T.{u}`. The inner let has
`T.{u}` as its body. The outer let binds that result and returns
it. Neither the annotations nor the other children mention `u`.

Both probes use `value.{v}` with `u` and `v` independently declared.
The good file expects `T.{v}`. The bad file expects `T.{u}` and must
reject at `probe`. Skipping the value of the outer let or the body
of the inner one would miss the required substitution.
