import Agentica.Ml.Tensor.ShapeRules.Laws
import Agentica.Ml.Tensor.ShapeRules.Proofs.TiledHeads

/-!
# The law `tiled_key_head_in_range`

`ml/shape_laws.agc` states a law over ml's `tiled_key_head`: where the
precondition `tiled_key_head_valid` holds (`v_index >= 0` and `k_heads >= 1`),
the key head that value head `v_index` reads is in `0...k_heads`. The
precondition is needed: off it, `tiled_key_head` answers `-1`. The translator
writes the implication and a witness that the precondition can hold into
`Agentica/Ml/Tensor/ShapeRules/Laws.lean`, and both are proved here.

Under the precondition the guards of `tiled_key_head` are false, so it is
`v_index % k_heads`, and the prelude's `AInt.mod_range` puts that remainder in
range. A runtime error in either function is not `.ok true`, so neither
satisfies the implication by accident.

The other half of the claim — that the translated law and precondition are
what the VM runs — is the differential test's (`scripts/difftest.py`).
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-- Where `v_index` is not negative and `k_heads` is at least 1, the translated
`tiled_key_head` is a remainder in `0...k_heads`. -/
theorem tiled_key_head_eq_mod (v k : AInt) (hv : 0 ≤ v.bits.toInt) (hk : 1 ≤ k.bits.toInt) :
    ∃ r, ShapeRules.tiled_key_head v k = pure r ∧ 0 ≤ r.bits.toInt ∧
      r.bits.toInt < k.bits.toInt := by
  obtain ⟨r, hr, -⟩ := AInt.mod_ok v k (by omega)
  refine ⟨r, ?_, AInt.mod_range v k r hv (by omega) hr⟩
  unfold ShapeRules.tiled_key_head
  rw [lt_zero_iff, lt_one_iff]
  have hv' : ¬ v.bits.toInt < 0 := by omega
  have hk' : ¬ k.bits.toInt < 1 := by omega
  simp only [hv', hk', decide_false, Bool.false_eq_true, ↓reduceIte]
  exact hr

/-- `a >= 0`, as a `decide` on the signed value. -/
theorem ge_zero_iff (a : AInt) : AInt.ge a (AInt.ofInt 0) = decide (0 ≤ a.bits.toInt) := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [h0]

/-- `a >= 1`, as a `decide` on the signed value. -/
theorem ge_one_iff (a : AInt) : AInt.ge a (AInt.ofInt 1) = decide (1 ≤ a.bits.toInt) := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [h1]

/-- The law of `ml/shape_laws.agc` under its precondition, as the translator
wrote it. -/
theorem tiled_key_head_in_range_law_holds : Laws.tiled_key_head_in_range_law := by
  intro v k h
  simp [Laws.tiled_key_head_valid, pure, Except.pure, ge_zero_iff, ge_one_iff] at h
  obtain ⟨r, hr, hr0, hrk⟩ := tiled_key_head_eq_mod v k h.1 h.2
  have hg : AInt.ge r (AInt.ofInt 0) = true := by
    rw [ge_zero_iff]
    simp [hr0]
  have hl : AInt.lt r k = true := (AInt.lt_iff r k).mpr hrk
  simp only [Laws.tiled_key_head_in_range, hr, pure, Except.pure, bind, Except.bind, hg, hl]
  rfl

/-- The witness of `ml/shape_laws.agc`, as the translator wrote it:
`v_index = 0` and `k_heads = 1` satisfy the precondition, so the implication
above is not vacuous. -/
theorem tiled_key_head_in_range_law_witness_holds : Laws.tiled_key_head_in_range_law_witness := by
  refine ⟨AInt.ofInt 0, AInt.ofInt 1, ?_⟩
  rfl

/-- The same implication without the `Prop` the translator wrote: it is what
the proof above gives, and it keeps the statement readable to a reader of
the law alone. -/
theorem tiled_key_head_in_range_true_of_valid (v k : AInt)
    (h : Laws.tiled_key_head_valid v k = .ok true) :
    Laws.tiled_key_head_in_range v k = .ok true :=
  tiled_key_head_in_range_law_holds v k h

/-- The same witness without the `Prop` the translator wrote. -/
theorem tiled_key_head_valid_witness : ∃ v k, Laws.tiled_key_head_valid v k = .ok true :=
  tiled_key_head_in_range_law_witness_holds

end Agentica.Ml.Tensor.ShapeRules.Proofs
