import Agentica.Ml.Tensor.ShapeRules.Laws
import Agentica.Ml.Tensor.ShapeRules.Proofs.Steps
import Agentica.Ml.Tensor.Shapes

/-!
# `volume` and the law `volume_exact`

`volume(shape)` of ml's `tensor/src/shapes.agc` is the product of the
dimensions, and it checks first that the product fits an `Int`: a negative
dimension, or a product past `Int.MAX`, is an `error`. The proofs here say
what it gives:

* `volume_spec`: with no negative dimension, `ok` of the product where it fits
  an `Int`, and the cutoff where it does not;
* `volume_not_halts`: it never halts. Its two error messages interpolate a
  `List`, which the translator does not write (`translator/main.agc` cuts
  them off), so the cutoff is the VM's `error`, never a halt;
* `volume_fits_iff`: `volume_fits` is `ok true` exactly where no dimension is
  negative and the product fits an `Int` (or a dimension is 0), so a
  precondition that is too strong would not pass;
* `volume_exact_law_holds`: the law of `ml/shape_laws.agc`, under
  `volume_fits` (no negative dimension, a product that fits an `Int`, or a
  zero dimension), `volume` is the product `offset_volume` computes, and 0
  when a dimension is 0.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Laws

open Agentica Agentica.Ml.Tensor Agentica.Ml.Tensor.ShapeRules.Proofs


/-- The product of the values of a list of dimensions. -/
def prod (l : _root_.List AInt) : Int := (l.map fun d => d.bits.toInt).prod

@[simp] theorem prod_nil : prod [] = 1 := rfl
@[simp] theorem prod_cons (d : AInt) (l : _root_.List AInt) : prod (d :: l) = d.bits.toInt * prod l := by
  simp [prod]

theorem prod_pos (l : _root_.List AInt) (h : ∀ d ∈ l, 1 ≤ d.bits.toInt) : 1 ≤ prod l := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    rw [prod_cons]
    have h1 := h d (by simp)
    have h2 := ih (fun e he => h e (by simp [he]))
    have := Int.mul_le_mul h1 h2 (by omega) (by omega)
    omega

theorem prod_zero (l : _root_.List AInt) (h : ∃ d ∈ l, d.bits.toInt = 0) (hn : ∀ d ∈ l, 0 ≤ d.bits.toInt) :
    prod l = 0 := by
  induction l with
  | nil => simp at h
  | cons d ds ih =>
    rw [prod_cons]
    by_cases hd : d.bits.toInt = 0
    · rw [hd]; simp
    · obtain ⟨e, he, he0⟩ := h
      have hes : e ∈ ds := by
        simp only [_root_.List.mem_cons] at he
        rcases he with rfl | he
        · exact absurd he0 hd
        · exact he
      rw [ih ⟨e, hes, he0⟩ (fun x hx => hn x (by simp [hx]))]
      simp

theorem prod_nonneg (l : _root_.List AInt) (h : ∀ d ∈ l, 0 ≤ d.bits.toInt) : 0 ≤ prod l := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    rw [prod_cons]
    exact Int.mul_nonneg (h d (by simp)) (ih (fun e he => h e (by simp [he])))

/-- The body of the first loop of `volume`: a negative dimension returns the cutoff. -/
def volBody1 (d : AInt) (_ : Option (Result AInt) × Unit) :
    M (ForInStep (Option (Result AInt) × Unit)) :=
  if d.lt (AInt.ofInt 0) = true then do
    let t1 ← (Agentica.cutoff : M String)
    pure (ForInStep.done (some (Result.error { message := t1 }), ()))
  else pure (ForInStep.yield (none, ()))

/-- The body of the second loop of `volume`: the overflow check, then the product. -/
def volBody2 (d : AInt) (__s : Option (Result AInt) × AInt) :
    M (ForInStep (Option (Result AInt) × AInt)) :=
  have total := __s.snd
  do
  let t2 ← (AInt.ofInt 9223372036854775807).div d
  if total.gt t2 = true then do
      let t3 ← (Agentica.cutoff : M String)
      pure (ForInStep.done (some (Result.error { message := t3 }), total))
    else do
      let __x ← total.mul d
      have total : AInt := __x
      pure (ForInStep.yield (none, total))

/-- The first loop of `volume` reaches the cutoff when a dimension is negative. -/
theorem vol_loop1_neg (l : _root_.List AInt) (h : ∃ d ∈ l, d.bits.toInt < 0) :
    forIn l ((none : Option (Result AInt)), ()) volBody1 = .error .cutoff := by
  induction l with
  | nil => simp at h
  | cons d ds ih =>
    rw [_root_.List.forIn_cons]
    by_cases hd : d.bits.toInt < 0
    · have : d.lt (AInt.ofInt 0) = true := by simp [AInt.lt, hd]
      simp [volBody1, this, Agentica.cutoff, Bind.bind, Except.bind]
    · have : d.lt (AInt.ofInt 0) = false := by simp [AInt.lt]; omega
      obtain ⟨e, he, he0⟩ := h
      have hes : e ∈ ds := by
        simp only [_root_.List.mem_cons] at he
        rcases he with rfl | he
        · exact absurd he0 hd
        · exact he
      simp only [volBody1, this, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
      exact ih ⟨e, hes, he0⟩

/-- With no negative dimension the first loop of `volume` finishes with no result. -/
theorem vol_loop1_nonneg (l : _root_.List AInt) (h : ∀ d ∈ l, 0 ≤ d.bits.toInt) :
    forIn l ((none : Option (Result AInt)), ()) volBody1 = pure (none, ()) := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [_root_.List.forIn_cons]
    have : d.lt (AInt.ofInt 0) = false := by
      have := h d (by simp)
      simp [AInt.lt]; omega
    simp only [volBody1, this, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
    exact ih (fun e he => h e (by simp [he]))

theorem ofInt_iv (x : AInt) : AInt.ofInt x.bits.toInt = x := Agentica.Range.ofInt_self x

theorem ofInt_val (n : Int) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) : (AInt.ofInt n).bits.toInt = n := by
  simp only [AInt.ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

/-- The second loop of `volume` multiplies the dimensions, and reaches the cutoff exactly when a product passes
`Int.MAX`; it never halts. -/
theorem vol_loop2 (l : _root_.List AInt) (hl : ∀ d ∈ l, 1 ≤ d.bits.toInt) :
    ∀ acc : AInt, 0 ≤ acc.bits.toInt → acc.bits.toInt ≤ 9223372036854775807 →
      forIn l ((none : Option (Result AInt)), acc) volBody2 =
        if acc.bits.toInt * prod l ≤ 9223372036854775807 then
          pure (none, AInt.ofInt (acc.bits.toInt * prod l))
        else .error .cutoff := by
  induction l with
  | nil =>
    intro acc h0 hm
    rw [prod_nil, Int.mul_one]
    simp only [hm, ↓reduceIte, ofInt_iv]
    rfl
  | cons d ds ih =>
    intro acc h0 hm
    have hd := hl d (by simp)
    have hds : ∀ e ∈ ds, 1 ≤ e.bits.toInt := fun e he => hl e (by simp [he])
    have hP := prod_pos ds hds
    have hdb := iv_bounds d
    obtain ⟨t2, e2, v2⟩ := div_pos (AInt.ofInt 9223372036854775807) d hd
    rw [Int.tdiv_eq_ediv_of_nonneg (by simp)] at v2
    simp only [vmax] at v2
    rw [_root_.List.forIn_cons]
    have hb : volBody2 d (none, acc) = (if acc.gt t2 = true then do
        let t3 ← (Agentica.cutoff : M String)
        pure (ForInStep.done (some (Result.error { message := t3 }), acc))
      else do
        let __x ← acc.mul d
        pure (ForInStep.yield (none, __x))) := by
      simp only [volBody2, e2, Bind.bind, Except.bind]
    rw [hb, prod_cons]
    by_cases hc : acc.bits.toInt ≤ 9223372036854775807 / d.bits.toInt
    · have hmul : acc.bits.toInt * d.bits.toInt ≤ 9223372036854775807 := (Int.le_ediv_iff_mul_le (by omega)).mp hc
      have hnn : 0 ≤ acc.bits.toInt * d.bits.toInt := Int.mul_nonneg h0 (by omega)
      obtain ⟨x, ex, vx⟩ := AInt.mul_ok acc d (by omega) (by omega)
      have hgt : acc.gt t2 = false := by simp [AInt.gt, v2]; omega
      simp only [hgt, Bool.false_eq_true, ↓reduceIte, ex, pure, Except.pure, Bind.bind, Except.bind]
      rw [ih hds x (by omega) (by omega), vx, Int.mul_assoc]
      rfl
    · have hbig : 9223372036854775807 < acc.bits.toInt * d.bits.toInt := by
        by_cases hh : acc.bits.toInt * d.bits.toInt ≤ 9223372036854775807
        · exact absurd ((Int.le_ediv_iff_mul_le (by omega)).mpr hh) hc
        · omega
      have hgt : acc.gt t2 = true := by simp [AInt.gt, v2]; omega
      have hbig' : 9223372036854775807 < acc.bits.toInt * (d.bits.toInt * prod ds) := by
        have h1 : acc.bits.toInt * d.bits.toInt ≤ acc.bits.toInt * d.bits.toInt * prod ds := by
          have := Int.mul_le_mul_of_nonneg_left hP (by omega : 0 ≤ acc.bits.toInt * d.bits.toInt)
          omega
        rw [← Int.mul_assoc]
        omega
      have hnot : ¬ acc.bits.toInt * (d.bits.toInt * prod ds) ≤ 9223372036854775807 := by omega
      simp [hgt, hnot, Agentica.cutoff, Bind.bind, Except.bind]

theorem volume_neg (l : _root_.List AInt) (h : ∃ d ∈ l, d.bits.toInt < 0) :
    Shapes.volume l = .error .cutoff := by
  have e1 : forIn l ((none : Option (Result AInt)), ()) (fun d (__s : Option (Result AInt) × Unit) =>
      if d.lt (AInt.ofInt 0) = true then do
        let t1 ← (Agentica.cutoff : M String)
        pure (ForInStep.done (some (Result.error { message := t1 }), ()))
      else pure (ForInStep.yield (none, ()))) = .error .cutoff := vol_loop1_neg l h
  unfold Shapes.volume
  rw [e1]
  rfl

theorem volume_zero (l : _root_.List AInt) (hn : ∀ d ∈ l, 0 ≤ d.bits.toInt) (hz : ∃ d ∈ l, d.bits.toInt = 0) :
    Shapes.volume l = .ok (.ok (AInt.ofInt 0)) := by
  obtain ⟨z, hzl, hz0⟩ := hz
  have hi : Agentica.List.include? l (AInt.ofInt 0) = true := by
    rw [Agentica.List.include?_iff]
    have : z = AInt.ofInt 0 := AInt.ext_toInt (by simp [hz0])
    exact this ▸ hzl
  have e1 : forIn l ((none : Option (Result AInt)), ()) (fun d (__s : Option (Result AInt) × Unit) =>
      if d.lt (AInt.ofInt 0) = true then do
        let t1 ← (Agentica.cutoff : M String)
        pure (ForInStep.done (some (Result.error { message := t1 }), ()))
      else pure (ForInStep.yield (none, ()))) = pure (none, ()) := vol_loop1_nonneg l hn
  unfold Shapes.volume
  rw [e1]
  simp only [hi, Bind.bind, Except.bind, pure, Except.pure, ↓reduceIte]

theorem volume_pos (l : _root_.List AInt) (hp : ∀ d ∈ l, 1 ≤ d.bits.toInt) :
    Shapes.volume l = if prod l ≤ 9223372036854775807 then .ok (.ok (AInt.ofInt (prod l))) else .error .cutoff := by
  have hi : Agentica.List.include? l (AInt.ofInt 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := (Agentica.List.include?_iff l (AInt.ofInt 0)).mp h
    have := hp _ this
    simp at this
  have e1 : forIn l ((none : Option (Result AInt)), ()) (fun d (__s : Option (Result AInt) × Unit) =>
      if d.lt (AInt.ofInt 0) = true then do
        let t1 ← (Agentica.cutoff : M String)
        pure (ForInStep.done (some (Result.error { message := t1 }), ()))
      else pure (ForInStep.yield (none, ()))) = pure (none, ()) :=
    vol_loop1_nonneg l (fun d hd => by have := hp d hd; omega)
  have e2 : forIn l ((none : Option (Result AInt)), AInt.ofInt 1) (fun d (__s : Option (Result AInt) × AInt) => do
      let t2 ← (AInt.ofInt 9223372036854775807).div d
      if __s.snd.gt t2 = true then do
          let t3 ← (Agentica.cutoff : M String)
          pure (ForInStep.done (some (Result.error { message := t3 }), __s.snd))
        else do
          let __x ← __s.snd.mul d
          pure (ForInStep.yield (none, __x))) =
      if (AInt.ofInt 1).bits.toInt * prod l ≤ 9223372036854775807 then
        pure (none, AInt.ofInt ((AInt.ofInt 1).bits.toInt * prod l))
      else .error .cutoff := vol_loop2 l hp (AInt.ofInt 1) (by simp) (by simp)
  unfold Shapes.volume
  rw [e1]
  dsimp only
  rw [e2]
  simp only [hi, Bind.bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, v1, Int.one_mul]
  by_cases hc : prod l ≤ 9223372036854775807
  · simp [hc]
  · simp [hc]

/-- For no negative dimension, `volume` is `ok` of the product where it fits an `Int`, and the cutoff (an `error`
that the VM returns) where it does not. -/
theorem volume_spec (l : _root_.List AInt) (hn : ∀ d ∈ l, 0 ≤ d.bits.toInt) :
    (prod l ≤ 9223372036854775807 → Shapes.volume l = .ok (.ok (AInt.ofInt (prod l)))) ∧
    (9223372036854775807 < prod l → Shapes.volume l = .error .cutoff) := by
  by_cases hz : ∃ d ∈ l, d.bits.toInt = 0
  · have h0 := prod_zero l hz hn
    refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [volume_zero l hn hz, h0]
  · have hp : ∀ d ∈ l, 1 ≤ d.bits.toInt := by
      intro d hd
      have := hn d hd
      by_cases h : d.bits.toInt = 0
      · exact absurd ⟨d, hd, h⟩ hz
      · omega
    rw [volume_pos l hp]
    constructor
    · intro h; simp [h]
    · intro h; simp [Int.not_le.mpr h]

/-- `volume` never halts: it gives a value, or the error a message cutoff stands for. -/
theorem volume_not_halts (l : _root_.List AInt) : ¬ Agentica.Halts (Shapes.volume l) := by
  rintro ⟨e, he, h⟩
  by_cases hneg : ∃ d ∈ l, d.bits.toInt < 0
  · rw [volume_neg l hneg] at h
    cases h
    exact he rfl
  · have hn : ∀ d ∈ l, 0 ≤ d.bits.toInt := by
      intro d hd
      by_cases h : d.bits.toInt < 0
      · exact absurd ⟨d, hd, h⟩ hneg
      · omega
    obtain ⟨h1, h2⟩ := volume_spec l hn
    by_cases hc : prod l ≤ 9223372036854775807
    · rw [h1 hc] at h
      cases h
    · rw [h2 (by omega)] at h
      cases h
      exact he rfl

/-- The body of the loop of `volume_fits`. -/
def fitsBody (d : AInt) (__s : Option Bool × AInt × Bool) : M (ForInStep (Option Bool × AInt × Bool)) :=
  if d.lt (AInt.ofInt 0) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
  else
    if d.eq (AInt.ofInt 0) = true then pure (ForInStep.yield (none, __s.snd.fst, true))
    else do
      let __x ← __s.snd.fst.div d
      pure (ForInStep.yield (none, __x, __s.snd.snd))

/-- With a negative dimension the loop of `volume_fits` stops with `false`, whatever the budget. -/
theorem fits_loop_neg (l : _root_.List AInt) (h : ∃ d ∈ l, d.bits.toInt < 0) :
    ∀ (b : AInt) (z : Bool), 0 ≤ b.bits.toInt →
      ∃ s', forIn l ((none : Option Bool), b, z) fitsBody = pure (some false, s') := by
  induction l with
  | nil => simp at h
  | cons d ds ih =>
    intro b z hb
    rw [_root_.List.forIn_cons]
    by_cases hd : d.bits.toInt < 0
    · have : d.lt (AInt.ofInt 0) = true := by simp [AInt.lt, hd]
      exact ⟨(b, z), by simp [fitsBody, this, pure, Except.pure, Bind.bind, Except.bind]⟩
    · have hd0 : 0 ≤ d.bits.toInt := by omega
      have hlt : d.lt (AInt.ofInt 0) = false := by simp [AInt.lt]; omega
      obtain ⟨e, he, he0⟩ := h
      have hes : e ∈ ds := by
        simp only [_root_.List.mem_cons] at he
        rcases he with rfl | he
        · exact absurd he0 hd
        · exact he
      by_cases hz : d.bits.toInt = 0
      · have heq : d.eq (AInt.ofInt 0) = true := by simp [AInt.eq_iff, hz]
        simp only [fitsBody, hlt, heq, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
        exact ih ⟨e, hes, he0⟩ b true hb
      · have heq : d.eq (AInt.ofInt 0) = false := by
          rw [Bool.eq_false_iff]; intro hh
          have := (AInt.eq_iff _ _).mp hh
          simp at this; omega
        obtain ⟨c, ec, vc⟩ := div_pos b d (by omega)
        rw [Int.tdiv_eq_ediv_of_nonneg hb] at vc
        have hc : 0 ≤ c.bits.toInt := by rw [vc]; exact Int.ediv_nonneg hb (by omega)
        simp only [fitsBody, hlt, heq, Bool.false_eq_true, ↓reduceIte, ec, pure, Except.pure, Bind.bind, Except.bind]
        exact ih ⟨e, hes, he0⟩ c z hc

/-- With every dimension positive the loop of `volume_fits` divides the budget by each, and it fits where the
product is at most the budget. -/
theorem fits_loop_pos (l : _root_.List AInt) (hp : ∀ d ∈ l, 1 ≤ d.bits.toInt) :
    ∀ (b : AInt) (z : Bool), 0 ≤ b.bits.toInt →
      ∃ b', forIn l ((none : Option Bool), b, z) fitsBody = pure (none, b', z) ∧
        0 ≤ b'.bits.toInt ∧ (1 ≤ b'.bits.toInt ↔ prod l ≤ b.bits.toInt) := by
  induction l with
  | nil =>
    intro b z hb
    refine ⟨b, rfl, hb, ?_⟩
    simp
  | cons d ds ih =>
    intro b z hb
    have hd := hp d (by simp)
    have hds : ∀ e ∈ ds, 1 ≤ e.bits.toInt := fun e he => hp e (by simp [he])
    rw [_root_.List.forIn_cons]
    have hlt : d.lt (AInt.ofInt 0) = false := by simp [AInt.lt]; omega
    have heq : d.eq (AInt.ofInt 0) = false := by
      rw [Bool.eq_false_iff]; intro hh
      have := (AInt.eq_iff _ _).mp hh
      simp at this; omega
    obtain ⟨c, ec, vc⟩ := div_pos b d (by omega)
    rw [Int.tdiv_eq_ediv_of_nonneg hb] at vc
    have hc : 0 ≤ c.bits.toInt := by rw [vc]; exact Int.ediv_nonneg hb (by omega)
    obtain ⟨b', eb, hb0, hiff⟩ := ih hds c z hc
    refine ⟨b', ?_, hb0, ?_⟩
    · simp only [fitsBody, hlt, heq, Bool.false_eq_true, ↓reduceIte, ec, pure, Except.pure, Bind.bind, Except.bind]
      exact eb
    · rw [hiff, vc, prod_cons, Int.mul_comm (d.bits.toInt)]
      exact Int.le_ediv_iff_mul_le (by omega)

/-- The body of the loop of `offset_volume`. -/
def offBody (s : AInt) (__s : AInt) : M (ForInStep AInt) := do
  let __x ← __s.mul s
  pure (ForInStep.yield __x)

/-- The loop of `offset_volume` multiplies the dimensions; it does not halt where the product fits. -/
theorem offset_loop (l : _root_.List AInt) (hp : ∀ d ∈ l, 1 ≤ d.bits.toInt) :
    ∀ acc : AInt, 0 ≤ acc.bits.toInt → acc.bits.toInt * prod l ≤ 9223372036854775807 →
      forIn l acc offBody = pure (AInt.ofInt (acc.bits.toInt * prod l)) := by
  induction l with
  | nil =>
    intro acc h0 hm
    rw [prod_nil, Int.mul_one, ofInt_iv]
    rfl
  | cons d ds ih =>
    intro acc h0 hm
    have hd := hp d (by simp)
    have hds : ∀ e ∈ ds, 1 ≤ e.bits.toInt := fun e he => hp e (by simp [he])
    have hP := prod_pos ds hds
    rw [prod_cons] at hm
    have hnn : 0 ≤ acc.bits.toInt * d.bits.toInt := Int.mul_nonneg h0 (by omega)
    have h1 : acc.bits.toInt * d.bits.toInt ≤ acc.bits.toInt * d.bits.toInt * prod ds := by
      have := Int.mul_le_mul_of_nonneg_left hP hnn
      omega
    have hmul : acc.bits.toInt * d.bits.toInt ≤ 9223372036854775807 := by
      rw [Int.mul_assoc] at h1
      omega
    obtain ⟨x, ex, vx⟩ := AInt.mul_ok acc d (by omega) (by omega)
    rw [_root_.List.forIn_cons]
    have hb : offBody d acc = pure (ForInStep.yield x) := by
      simp only [offBody, ex, pure, Except.pure, Bind.bind, Except.bind]
    rw [hb]
    simp only [pure, Except.pure, Bind.bind, Except.bind]
    rw [ih hds x (by omega) (by rw [vx, Int.mul_assoc]; exact hm), vx, Int.mul_assoc, prod_cons]
    rfl

/-- The loop of `volume_fits` over nonnegative dimensions ends with no result, and its zero flag is set exactly where
a dimension is 0. -/
theorem fits_loop_nonneg (l : _root_.List AInt) (hn : ∀ d ∈ l, 0 ≤ d.bits.toInt) :
    ∀ (b : AInt) (z : Bool), 0 ≤ b.bits.toInt →
      ∃ b' z', forIn l ((none : Option Bool), b, z) fitsBody = pure (none, b', z') ∧
        (z' = true ↔ z = true ∨ ∃ d ∈ l, d.bits.toInt = 0) := by
  induction l with
  | nil =>
    intro b z hb
    exact ⟨b, z, rfl, by simp⟩
  | cons d ds ih =>
    intro b z hb
    have hd := hn d (by simp)
    have hds : ∀ e ∈ ds, 0 ≤ e.bits.toInt := fun e he => hn e (by simp [he])
    rw [_root_.List.forIn_cons]
    have hlt : d.lt (AInt.ofInt 0) = false := by simp [AInt.lt]; omega
    by_cases hz : d.bits.toInt = 0
    · have heq : d.eq (AInt.ofInt 0) = true := by simp [AInt.eq_iff, hz]
      obtain ⟨b', z', e, hz'⟩ := ih hds b true hb
      refine ⟨b', z', ?_, ?_⟩
      · simp only [fitsBody, hlt, heq, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
        exact e
      · rw [hz']
        simp [exists_eq_or_imp, hz]
    · have heq : d.eq (AInt.ofInt 0) = false := by
        rw [Bool.eq_false_iff]; intro hh
        have := (AInt.eq_iff _ _).mp hh
        simp at this; omega
      obtain ⟨c, ec, vc⟩ := div_pos b d (by omega)
      rw [Int.tdiv_eq_ediv_of_nonneg hb] at vc
      have hc : 0 ≤ c.bits.toInt := by rw [vc]; exact Int.ediv_nonneg hb (by omega)
      obtain ⟨b', z', e, hz'⟩ := ih hds c z hc
      refine ⟨b', z', ?_, ?_⟩
      · simp only [fitsBody, hlt, heq, Bool.false_eq_true, ↓reduceIte, ec, pure, Except.pure, Bind.bind, Except.bind]
        exact e
      · rw [hz']
        simp [exists_eq_or_imp, hz]

/-- `volume_fits` from the result of its loop. -/
theorem volume_fits_of_loop (l : _root_.List AInt) (r : Option Bool × AInt × Bool)
    (h : forIn l ((none : Option Bool), AInt.ofInt 9223372036854775807, false) fitsBody = pure r) :
    Laws.volume_fits l = pure (match r.1 with
      | some v => v
      | none => if r.2.2 = true then true else AInt.ge r.2.1 (AInt.ofInt 1)) := by
  have e : forIn l ((none : Option Bool), AInt.ofInt 9223372036854775807, false) (fun d (__s : Option Bool × AInt × Bool) =>
      if d.lt (AInt.ofInt 0) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
      else
        if d.eq (AInt.ofInt 0) = true then pure (ForInStep.yield (none, __s.snd.fst, true))
        else do
          let __x ← __s.snd.fst.div d
          pure (ForInStep.yield (none, __x, __s.snd.snd))) = pure r := h
  unfold Laws.volume_fits
  dsimp only
  rw [e]
  obtain ⟨o, b', z⟩ := r
  cases o <;> rfl

/-- `volume_fits` is `ok true` exactly where no dimension is negative and the product fits (or a dimension is 0). -/
theorem volume_fits_iff (l : _root_.List AInt) :
    Laws.volume_fits l = .ok true ↔
      (∀ d ∈ l, 0 ≤ d.bits.toInt) ∧ ((∃ d ∈ l, d.bits.toInt = 0) ∨ prod l ≤ 9223372036854775807) := by
  constructor
  · intro h
    have hnn : ∀ d ∈ l, 0 ≤ d.bits.toInt := by
      intro d hd
      by_cases hneg : d.bits.toInt < 0
      · exfalso
        obtain ⟨s', hs'⟩ := fits_loop_neg l ⟨d, hd, hneg⟩ (AInt.ofInt 9223372036854775807) false (by simp)
        rw [volume_fits_of_loop l _ hs'] at h
        simp [pure, Except.pure] at h
      · omega
    refine ⟨hnn, ?_⟩
    by_cases hz : ∃ d ∈ l, d.bits.toInt = 0
    · exact Or.inl hz
    · right
      have hp : ∀ d ∈ l, 1 ≤ d.bits.toInt := by
        intro d hd
        have := hnn d hd
        by_cases h0 : d.bits.toInt = 0
        · exact absurd ⟨d, hd, h0⟩ hz
        · omega
      obtain ⟨b', eb, hb0, hiff⟩ := fits_loop_pos l hp (AInt.ofInt 9223372036854775807) false (by simp)
      rw [volume_fits_of_loop l _ eb] at h
      simp only [pure, Except.pure, Bool.false_eq_true, ↓reduceIte, AInt.ge, v1] at h
      have h1 : 1 ≤ b'.bits.toInt := by simpa using h
      simpa using hiff.mp h1
  · rintro ⟨hnn, hz | hfit⟩
    · obtain ⟨b', z', e, hz'⟩ := fits_loop_nonneg l hnn (AInt.ofInt 9223372036854775807) false (by simp)
      have hzt : z' = true := hz'.mpr (Or.inr hz)
      rw [volume_fits_of_loop l _ e]
      simp [hzt, pure, Except.pure]
    · by_cases hz : ∃ d ∈ l, d.bits.toInt = 0
      · obtain ⟨b', z', e, hz'⟩ := fits_loop_nonneg l hnn (AInt.ofInt 9223372036854775807) false (by simp)
        have hzt : z' = true := hz'.mpr (Or.inr hz)
        rw [volume_fits_of_loop l _ e]
        simp [hzt, pure, Except.pure]
      · have hp : ∀ d ∈ l, 1 ≤ d.bits.toInt := by
          intro d hd
          have := hnn d hd
          by_cases h0 : d.bits.toInt = 0
          · exact absurd ⟨d, hd, h0⟩ hz
          · omega
        obtain ⟨b', eb, hb0, hiff⟩ := fits_loop_pos l hp (AInt.ofInt 9223372036854775807) false (by simp)
        have h1 : 1 ≤ b'.bits.toInt := hiff.mpr (by simpa using hfit)
        rw [volume_fits_of_loop l _ eb]
        simp only [pure, Except.pure, Bool.false_eq_true, ↓reduceIte, AInt.ge, v1]
        simp [h1]

theorem volume_fits_ok (l : _root_.List AInt) (h : Laws.volume_fits l = .ok true) :
    (∀ d ∈ l, 0 ≤ d.bits.toInt) ∧ ((∃ d ∈ l, d.bits.toInt = 0) ∨ prod l ≤ 9223372036854775807) :=
  (volume_fits_iff l).mp h

/-- `offset_volume` of positive dimensions whose product fits is that product. -/
theorem offset_volume_eq (l : _root_.List AInt) (hp : ∀ d ∈ l, 1 ≤ d.bits.toInt)
    (hm : prod l ≤ 9223372036854775807) : Laws.offset_volume l = pure (AInt.ofInt (prod l)) := by
  have e : forIn l (AInt.ofInt 1) (fun s (__s : AInt) => do
      let __x ← __s.mul s
      pure (ForInStep.yield __x)) = pure (AInt.ofInt ((AInt.ofInt 1).bits.toInt * prod l)) :=
    offset_loop l hp (AInt.ofInt 1) (by simp) (by simpa using hm)
  unfold Laws.offset_volume
  dsimp only
  rw [e]
  simp only [v1, Int.one_mul, pure, Except.pure, Bind.bind, Except.bind]

/-- The law `volume_exact` of `ml/shape_laws.agc`, as the translator wrote it. -/
theorem volume_exact_law_holds : Laws.volume_exact_law := by
  intro l h
  obtain ⟨hnn, hzp⟩ := volume_fits_ok l h
  unfold Laws.volume_exact
  by_cases hz : ∃ d ∈ l, d.bits.toInt = 0
  · obtain ⟨z, hzl, hz0⟩ := hz
    have hi : Agentica.List.include? l (AInt.ofInt 0) = true := by
      rw [Agentica.List.include?_iff]
      have : z = AInt.ofInt 0 := AInt.ext_toInt (by simp [hz0])
      exact this ▸ hzl
    rw [volume_zero l hnn ⟨z, hzl, hz0⟩]
    simp [Agentica.Result.unwrap!, hi, AInt.eq, Bind.bind, Except.bind, pure, Except.pure]
  · have hp : ∀ d ∈ l, 1 ≤ d.bits.toInt := by
      intro d hd
      have := hnn d hd
      by_cases h0 : d.bits.toInt = 0
      · exact absurd ⟨d, hd, h0⟩ hz
      · omega
    have hfit : prod l ≤ 9223372036854775807 := by
      rcases hzp with hzz | hf
      · exact absurd hzz hz
      · exact hf
    have hi : Agentica.List.include? l (AInt.ofInt 0) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      have := hp _ ((Agentica.List.include?_iff l (AInt.ofInt 0)).mp hh)
      simp at this
    rw [(volume_spec l hnn).1 hfit, offset_volume_eq l hp hfit]
    simp [Agentica.Result.unwrap!, hi, AInt.eq, Bind.bind, Except.bind, pure, Except.pure]

/-- The precondition can hold: the shape `[2, 3]`. -/
theorem volume_exact_law_witness_holds : Laws.volume_exact_law_witness :=
  ⟨[AInt.ofInt 2, AInt.ofInt 3], rfl⟩

end Agentica.Ml.Tensor.ShapeRules.Laws
