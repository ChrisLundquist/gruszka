-- Input for scripts/nested_vectors.py proof (Lean 4.36: later versions do
-- not let Boxed eliminate into Type). Finding the induction hypothesis of
-- `mk` reduces its field's type, which opens the proof of `boxed`, and the
-- let `q` in that proof becomes part of the recursor's type.
set_option linter.unusedVariables false
set_option genSizeOf false
inductive Tag : Type where
  | t : Tag
inductive Yes : Prop where
  | intro : Yes
inductive Boxed : Tag → Prop where
  | intro (l : Yes) : Boxed Tag.t
theorem boxed : Boxed Tag.t :=
  (fun (u : Yes) => Boxed.intro (have q := u; q)) Yes.intro
inductive ProofLet : Type where
  | mk : (@Boxed.rec (fun _ _ => Type) (fun l => (w : (let v := l; Yes)) → ProofLet) Tag.t boxed) → ProofLet
