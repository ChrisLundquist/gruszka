-- Input for scripts/nested_vectors.py. An ordinary parameterized container
-- keeps the exports self-contained and avoids relying on Init declarations.
set_option linter.unusedVariables false

inductive NestList (α : Type) where
  | nil
  | cons : α → NestList α → NestList α

inductive BinderNest where
  | a : NestList ((x : Prop) → BinderNest) → BinderNest
  | b : NestList ({x : Prop} → BinderNest) → BinderNest

inductive LetNest where
  | a : NestList (let x := Prop; LetNest) → LetNest
  | b : NestList (have x := Prop; LetNest) → LetNest

-- The generator wraps one parameter in metadata after export. In 4.38
-- metadata would have affected the kernel's original auxiliary count.
inductive MdNest where
  | a : NestList ((x : Prop) → MdNest) → MdNest
  | b : NestList ((x : Prop) → MdNest) → MdNest

inductive SameLet where
  | a : NestList (let x := Prop; SameLet) → SameLet
  | b : NestList (let x := Prop; SameLet) → SameLet

inductive NameNest where
  | a : NestList ((x : Prop) → NameNest) → NameNest
  | b : NestList ((y : Prop) → NameNest) → NameNest

mutual
  inductive MutualNest where
    | a : NestList ((x : Prop) → MutualNest) → MutualNest
    | more : OtherNest → MutualNest
  inductive OtherNest where
    | b : NestList ({x : Prop} → MutualNest) → OtherNest
    | c : NestList ((x : Prop) → MutualNest) → OtherNest
end
