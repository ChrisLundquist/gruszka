# Byte array and String literals

A literal stands for one term that could be written out in the checked
environment. A computation rule may shorten reduction only after it has
been shown to agree with that term.

## Construction

The literal with bytes `b…` stands for
`ByteArray.mk (Array.mk.{0} UInt8 [UInt8.ofNat b, …])`, the list built with
`List.nil.{0}` and `List.cons.{0}`. The constants it needs must be safe and
declared before it, and their whole signatures are checked: universe
parameters, argument types and result. An extra argument in `nil`, say a
proof of `False`, cannot hide behind a result of type `List`. The same
condition holds when the literal is typed and when it is expanded, and
projections, recursors and the machine for closed computations all use the
same expansion.

Literals with different bytes are never taken to be unequal in the logic:
a file's `UInt8.ofNat` need not be injective.

## Checking the shortcuts

Write `S l` and `G l i` for the file's `ByteArray.size` and
`ByteArray.getAsNat!` applied to the array of the list `l`. On fresh
`x : UInt8`, `t : List UInt8` and `i : Nat` the kernel checks by
definitional equality:

    S []                    = 0
    S (x :: t)              = Nat.succ (S t)
    G [] i                  = 0
    G (x :: t) (Nat.succ i) = G t i
    G (UInt8.ofNat b :: t) 0 = b      for every b from 0 to 255

By induction on the list this gives the native result for every literal and
every index, out of range and beyond a machine word included. Nothing is
assumed about how `UInt8` is represented. If an equation, a type or the
resources are missing, the definition is unfolded as usual.

An operation may be declared before `UInt8.ofNat`. Its declaration is
checked where it stands, its equations in a prefix that also holds the
literal's constants, after the Nat operations and with its own shortcut
off. The Kompot trace includes what the validation read.

## Strings

A String literal stands for `String.ofList [Char.ofNat c, …]`, in Lean 4.38
exports too, and needs `String.ofList` before it. Its fields are read from
the constructor this really reduces to. The kernel never makes up a proof
that the encoding is valid UTF-8, and has no shortcut from a string to its
bytes: one that proved the conversion again at each projection cost 13
times the cycles on one CFSG theorem.
