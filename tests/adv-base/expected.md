# Checking a lambda against a function type

Each `good_expected_*.ndjson` and `bad_expected_*.ndjson` pair consists of small, synthetic lean4export records. The last declaration is `probe`. The good version must pass and the bad version must be rejected at `probe`. The declarations use independent types `B` and `T`.

| Pair | What the bad version changes |
| --- | --- |
| `same_id_context` | The actual and expected domains both name variable zero. One refers to a local type, the other to the earlier argument `B`. |
| `same_id_universe` | The same domain term uses a different universe substitution on each side. |
| `erased_domain` | A beta redex in the domain discards an ill-typed argument. |
| `erased_level` | An alias ignores a universe argument that refers to an undeclared level. |
| `shadow` | Two local variables have the same type. A dependent result uses the wrong one. |
| `cache_expected` | The same lambda occurs twice, with a different required domain the second time. |
| `lambda_head` | The function being applied is itself a lambda. Its inferred function type requires a different domain for the argument. |
| `dependent_codomain` | The result type depends on a different value from the one passed to the outer function. |
| `type_alias` | The domain alias unfolds to `B` when `T` is required. The good version unfolds to `T`. |
| `capture_64` | A lambda passed to `k : (B → T) → T` reads its 64th enclosing variable, just beyond the first mask word. That outermost variable has type `T` in the good case and `B` in the bad case. |

## Nested binders

Two additional pairs check the same rule under nested binders. In
`nested_lambda_shared` the second use of a shared function changes
the required type of its inner argument. In `nested_let_erased` the
body ignores a let binding with an ill-typed value. Both must reject
at `probe` even if a previous visit used a different checking path.

## Last argument of an application

The `spine_last_argument` pair applies a let-bound function to fifteen
arguments. Its result indexes a dependent type. Fifteen arguments leave
one free word in the inline buffer. The bad case changes just the last
argument in the value, so it must reject at `probe`.

## Declarations, aliases and dependent arguments

These files use the same synthetic prelude. Each one ends in `probe`. A `good_` file must pass and a `bad_` file must be rejected at `probe`. Some bad files share one good counterpart.

| File | What it checks |
| --- | --- |
| `good_expected_decl_two_binders` | `T → B → T` with `fun (a : T) (b : B) => a`. Both binder domains are the same terms in the type and the value. |
| `bad_expected_decl_second_domain` | The first domain is shared. The value's second binder has domain `T` where the type has `B`. |
| `bad_expected_decl_body_variable` | Both domains are shared. The body returns the `B` variable where `T` is required. |
| `bad_expected_decl_extra_lambda` | The value has one more lambda than the type has binders. |
| `good_expected_decl_dependent_domain`, `bad_expected_decl_dependent_domain` | The second domain `Q a` is the same term on both sides. In the bad file the value's first binder has type `B`, so that term names a different variable. |
| `good_expected_decl_alias`, `bad_expected_decl_alias` | The declared type is a definition that unfolds to `T → T`. The bad value's binder has domain `B`. |
| `good_expected_decl_alias_nested`, `bad_expected_decl_alias_nested` | One shared binder, then an alias for the rest of the type. The bad file changes the shared domain and the returned variable. |
| `good_expected_dependent_argument`, `bad_expected_dependent_argument`, `bad_expected_dependent_argument_body` | `k : (A : Type) → (A → A) → T` applied to a type and a lambda. The bad files pass a different type first, or return a `B` from the lambda. |
| `bad_expected_not_a_function` | A lambda passed where the function expects `T`, which is no function type. |
| `good_expected_theorem`, `bad_expected_theorem` | A theorem whose statement and proof share their binder domains. |
| `good_expected_partial`, `bad_expected_partial`, `good_expected_unsafe`, `bad_expected_unsafe` | Partial and unsafe definitions do not share binders with their type. A wrong body is still rejected. |
