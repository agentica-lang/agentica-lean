import Agentica.Prelude.Int

/-!
# The sized integer types

Agentica has `Int8`, `Int16`, `Int32`, `UInt8`, `UInt16`, `UInt32` and
`UInt64` (`compiler/catalog/builtins_sized.agc`; the page
`site/content/library/text-and-data/numbers.md`). The VM holds a value of a
narrow type (8 to 32 bits) as an `Int` that the type holds, and a `UInt64`
under a tag of its own (`vm/numbers.c`).

Here each type is its bits: `AUnsigned w` reads them as unsigned and
`ASigned w` as two's complement. A narrow value of the VM is an `Int` in the
range of its type, so it has exactly one form here, and the reverse. Like
`AInt`, these types have no arithmetic or order instances: Lean's own `UInt8`
and the others wrap, and the VM's operators on these types are their own
builtins. The names start with `A` so they do not meet Lean's `UInt8`.
-/

namespace Agentica

/-- An unsigned value of `w` bits: `bits.toNat` is the Agentica value. -/
structure AUnsigned (w : Nat) where
  /-- The bits of the value. -/
  bits : BitVec w
  deriving DecidableEq, Repr

/-- A signed value of `w` bits: `bits.toInt` is the Agentica value. -/
structure ASigned (w : Nat) where
  /-- The bits of the value, two's complement. -/
  bits : BitVec w
  deriving DecidableEq, Repr

/-- Agentica `UInt8`. -/
abbrev AUInt8 := AUnsigned 8
/-- Agentica `UInt16`. -/
abbrev AUInt16 := AUnsigned 16
/-- Agentica `UInt32`. -/
abbrev AUInt32 := AUnsigned 32
/-- Agentica `UInt64`. -/
abbrev AUInt64 := AUnsigned 64
/-- Agentica `Int8`. -/
abbrev AInt8 := ASigned 8
/-- Agentica `Int16`. -/
abbrev AInt16 := ASigned 16
/-- Agentica `Int32`. -/
abbrev AInt32 := ASigned 32

/-! Literals: the checker gives a literal the type it must have, and refuses
one that the type does not hold, so `ofInt` of a literal keeps its value. -/

/-- A `UInt8` literal. -/
def AUInt8.ofInt (n : Int) : AUInt8 := ⟨BitVec.ofInt 8 n⟩
/-- A `UInt16` literal. -/
def AUInt16.ofInt (n : Int) : AUInt16 := ⟨BitVec.ofInt 16 n⟩
/-- A `UInt32` literal. -/
def AUInt32.ofInt (n : Int) : AUInt32 := ⟨BitVec.ofInt 32 n⟩
/-- A `UInt64` literal. -/
def AUInt64.ofInt (n : Int) : AUInt64 := ⟨BitVec.ofInt 64 n⟩
/-- An `Int8` literal. -/
def AInt8.ofInt (n : Int) : AInt8 := ⟨BitVec.ofInt 8 n⟩
/-- An `Int16` literal. -/
def AInt16.ofInt (n : Int) : AInt16 := ⟨BitVec.ofInt 16 n⟩
/-- An `Int32` literal. -/
def AInt32.ofInt (n : Int) : AInt32 := ⟨BitVec.ofInt 32 n⟩

end Agentica
