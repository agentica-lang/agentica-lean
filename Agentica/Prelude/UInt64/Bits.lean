import Agentica.Prelude.Sized

/-!
# `UInt64.bit_and`

The AND of the 64 bits (`vm/numbers.c`, `builtin_uint64_bit_and` of
`UINT64_BINARY`). It never halts.
-/

namespace Agentica

/-- Agentica `UInt64.bit_and(a, b)` (`builtin_uint64_bit_and`). -/
def AUInt64.bit_and (a b : AUInt64) : AUInt64 := ⟨a.bits &&& b.bits⟩

theorem AUInt64.toNat_bit_and (a b : AUInt64) :
    (AUInt64.bit_and a b).bits.toNat = a.bits.toNat &&& b.bits.toNat :=
  BitVec.toNat_and _ _

example : AUInt64.bit_and (AUInt64.ofInt (-1)) (AUInt64.ofInt 255) = AUInt64.ofInt 255 := rfl

end Agentica
