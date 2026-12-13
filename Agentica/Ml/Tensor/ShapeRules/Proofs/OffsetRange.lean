import Agentica.Ml.Tensor.ShapeRules.Laws
import Agentica.Ml.Tensor.ShapeRules.Proofs.Offset
import Agentica.Ml.Tensor.ShapeRules.Proofs.TiledKeyHeadRange

/-!
# The law `offset_in_range`

`ml/shape_laws.agc` states a law over ml's `offset`: where the precondition
`offset_valid` holds (the index is inside the box of the shape, the lengths
fit in an `Int`, and the volume fits in an `Int`), the offset lies in
`0...offset_volume(shape)`. The precondition is needed: off it the offset
leaves the range, as shape `[2, 3]` with index `[2, 0]` shows (offset 6,
volume 6), or the computation halts. The translator writes the implication
and a witness that the precondition can hold into
`Agentica/Ml/Tensor/ShapeRules/Laws.lean`, and both are proved here.

The proof reads the precondition backwards: its loops give the box, the
length bound and the exact volume product, so the lists are `ints` of
naturals inside the box with volume below `2^63`. There the translated
`offset` is the hand model (`Proofs/Offset.lean`), whose offset is below the
volume (`Model.offset_lt`), and `offset_volume` is that volume. A runtime
error in either function is not `.ok true`, so neither satisfies the
implication by accident.

The other half of the claim — that the translated law and precondition are
what the VM runs — is the differential test's (`scripts/difftest.py`).
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs
open Agentica.Model

theorem bind_eq_pure {α β : Type} {m : M α} {k : α → M β} {b : β}
    (h : (m >>= k) = pure b) : ∃ a, m = pure a ∧ k a = pure b := by
  cases m with
  | error e =>
    simp only [Bind.bind, Except.bind] at h
    cases h
  | ok a => exact ⟨a, rfl, by simpa only [Bind.bind, Except.bind] using h⟩

theorem mul_bits {a b c : AInt} (h : AInt.mul a b = pure c) :
    c.bits.toInt = a.bits.toInt * b.bits.toInt := by
  by_cases ho : a.bits.smulOverflow b.bits = true
  · simp only [AInt.mul, ho, ↓reduceIte] at h
    cases h
  · simp only [AInt.mul, ho, ↓reduceIte, Bool.false_eq_true, pure, Except.pure] at h
    cases h
    exact BitVec.toInt_mul_of_not_smulOverflow ho

theorem add_bits {a b c : AInt} (h : AInt.add a b = pure c) :
    c.bits.toInt = a.bits.toInt + b.bits.toInt := by
  by_cases ho : a.bits.saddOverflow b.bits = true
  · simp only [AInt.add, ho, ↓reduceIte] at h
    cases h
  · simp only [AInt.add, ho, ↓reduceIte, Bool.false_eq_true, pure, Except.pure] at h
    cases h
    exact BitVec.toInt_add_of_not_saddOverflow ho

theorem at_eq_get {I : _root_.List AInt} {axis item : AInt}
    (h : Agentica.List.at I axis = pure item) :
    ∃ hi : axis.bits.toNat < I.length, item = I[axis.bits.toNat]'hi ∧
      0 ≤ axis.bits.toInt ∧ axis.bits.toInt < I.length := by
  have hb := (Agentica.List.at_ok_iff I axis).mp ⟨item, h⟩
  obtain ⟨hi, hok⟩ := Agentica.List.at_ok I axis hb.1 hb.2
  refine ⟨hi, ?_, hb⟩
  simp only [pure, Except.pure] at h
  rw [hok] at h
  cases h
  rfl

/-- The first loop of `offset_valid`, read backwards: a run that reaches its end
saw a counter below `2^63`, a flag that is the conjunction of the bounds, and
the exact product of the shape entries. -/
theorem loop1_true {I : _root_.List AInt}
    {f : AInt → Bool × AInt × AInt → M (ForInStep (Bool × AInt × AInt))}
    (hf : ∀ (s : AInt) (flag : Bool) (vol axis : AInt),
      (∃ e, f s (flag, vol, axis) = .error e) ∨
      ∃ item vol' axis',
        Agentica.List.at I axis = pure item ∧
        AInt.mul vol s = pure vol' ∧
        AInt.add axis (AInt.ofInt 1) = pure axis' ∧
        f s (flag, vol, axis) = pure (ForInStep.yield
          ((if (if flag = true then AInt.ge item (AInt.ofInt 0) else false) = true
            then AInt.lt item s else false), vol', axis'))) :
    ∀ (S J : _root_.List AInt) (k : Nat) (p : Int) (flag : Bool) (vol : AInt)
      (st : Bool × AInt × AInt),
      J = I.drop k → k < 2 ^ 63 → vol.bits.toInt = p →
      forIn S (flag, vol, AInt.ofInt k) f = pure st →
      st.2.2 = AInt.ofInt (k + S.length) ∧ k + S.length < 2 ^ 63 ∧
      st.2.1.bits.toInt = p * (S.map fun s => s.bits.toInt).prod ∧
      (st.1 = true → flag = true ∧ ∀ t (ht : t < S.length) (hJ : t < J.length),
        0 ≤ (J[t]'hJ).bits.toInt ∧ (J[t]'hJ).bits.toInt < (S[t]'ht).bits.toInt) := by
  intro S
  induction S with
  | nil =>
    intro J k p flag vol st _ hk hp h
    simp only [_root_.List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    cases h
    refine ⟨by simp, by simpa using hk, by simp [hp], ?_⟩
    intro hst
    exact ⟨hst, fun t ht => by simp at ht⟩
  | cons s S ih =>
    intro J k p flag vol st hJ hk hp h
    have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
    have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
    rcases hf s flag vol (AInt.ofInt k) with ⟨e, he⟩ |
      ⟨item₀, vol', axis', hat, hmul, hadd, hstep⟩
    · rw [_root_.List.forIn_cons, he] at h
      simp only [Bind.bind, Except.bind] at h
      cases h
    · obtain ⟨hi, hitem, -, hlt⟩ := at_eq_get hat
      rw [AInt.ofInt_toInt hk] at hlt
      have hkn : (AInt.ofInt k).bits.toNat = k := by
        simp only [AInt.ofInt, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hkn] at hitem
      rw [_root_.List.forIn_cons, hstep] at h
      simp only [pure, Except.pure, Bind.bind, Except.bind] at h
      have haxisbits : axis'.bits.toInt = (k : Int) + 1 := by
        rw [add_bits hadd, AInt.ofInt_toInt hk, h1]
      have hk1 : k + 1 < 2 ^ 63 := by
        have hlt2 := axis'.bits.toInt_lt
        rw [haxisbits] at hlt2
        omega
      have haxis : axis' = AInt.ofInt (((k + 1 : Nat) : Int)) := by
        apply AInt.ext_toInt
        rw [haxisbits, AInt.ofInt_toInt hk1]
        omega
      rw [haxis] at h
      have hvolbits : vol'.bits.toInt = p * s.bits.toInt := by
        rw [mul_bits hmul, hp]
      have hklen : k < I.length := by omega
      have hsplit : I.drop k = I[k]'hklen :: I.drop (k + 1) :=
        _root_.List.drop_eq_getElem_cons hklen
      cases J with
      | nil =>
        rw [hsplit] at hJ
        cases hJ
      | cons item Jrest =>
        rw [hsplit] at hJ
        injection hJ with hitemJ hJrest
        have hitemeq : item₀ = item := by rw [hitem, hitemJ]
        obtain ⟨hax, hklen, hvol, hbound⟩ :=
          ih Jrest (k + 1) (p * s.bits.toInt)
            (if (if flag = true then AInt.ge item₀ (AInt.ofInt 0) else false) = true
              then AInt.lt item₀ s else false)
            vol' st hJrest hk1 hvolbits h
        refine ⟨?_, by simp only [_root_.List.length_cons]; omega, ?_, ?_⟩
        · rw [hax]
          congr 1
          simp only [_root_.List.length_cons]
          omega
        · rw [hvol]
          simp only [_root_.List.map_cons, _root_.List.prod_cons]
          exact Int.mul_assoc _ _ _
        · intro hst1
          obtain ⟨hflag', hrest⟩ := hbound hst1
          have hcond := hflag'
          cases flag with
          | false => simp at hcond
          | true =>
            simp only [↓reduceIte] at hcond
            have hge : (AInt.ge item₀ (AInt.ofInt 0)) = true := by
              by_cases hg : AInt.ge item₀ (AInt.ofInt 0) = true
              · exact hg
              · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hcond
            have hltitem : AInt.lt item₀ s = true := by
              simp only [hge, ↓reduceIte] at hcond
              exact hcond
            have hb0 : 0 ≤ item.bits.toInt ∧ item.bits.toInt < s.bits.toInt := by
              rw [← hitemeq]
              constructor
              · have := (AInt.ge_iff item₀ (AInt.ofInt 0)).mp hge
                rwa [h0] at this
              · exact (AInt.lt_iff item₀ s).mp hltitem
            refine ⟨rfl, ?_⟩
            intro t ht hJt
            cases t with
            | zero =>
              simpa using hb0
            | succ t =>
              have ht' : t < S.length := by
                simp only [_root_.List.length_cons] at ht
                omega
              have hJt' : t < Jrest.length := by
                simp only [_root_.List.length_cons] at hJt
                omega
              have hb := hrest t ht' hJt'
              simpa using hb
/-- The counting loop of `offset_valid`, read backwards: a run that reaches its
end counted without overflow, so the length it counted stays below `2^63`. -/
theorem count_true {g : AInt → AInt → M (ForInStep AInt)}
    (hg : ∀ (x acc : AInt),
      (∃ e, g x acc = .error e) ∨
      ∃ acc', g x acc = pure (ForInStep.yield acc') ∧
        AInt.add acc (AInt.ofInt 1) = pure acc') :
    ∀ (xs : _root_.List AInt) (k : Nat) (st : AInt),
      k < 2 ^ 63 → forIn xs (AInt.ofInt k) g = pure st →
      st = AInt.ofInt (((k + xs.length : Nat) : Int)) ∧ k + xs.length < 2 ^ 63 := by
  intro xs
  induction xs with
  | nil =>
    intro k st hk h
    simp only [_root_.List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    cases h
    exact ⟨by simp, by simpa using hk⟩
  | cons x xs ih =>
    intro k st hk h
    have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
    rcases hg x (AInt.ofInt k) with ⟨e, he⟩ | ⟨acc', hstep, hadd⟩
    · rw [_root_.List.forIn_cons, he] at h
      simp only [Bind.bind, Except.bind] at h
      cases h
    · rw [_root_.List.forIn_cons, hstep] at h
      simp only [pure, Except.pure, Bind.bind, Except.bind] at h
      have hbits : acc'.bits.toInt = (k : Int) + 1 := by
        rw [add_bits hadd, AInt.ofInt_toInt hk, h1]
      have hk1 : k + 1 < 2 ^ 63 := by
        have hlt := acc'.bits.toInt_lt
        rw [hbits] at hlt
        omega
      have hacc : acc' = AInt.ofInt (((k + 1 : Nat) : Int)) := by
        apply AInt.ext_toInt
        rw [hbits, AInt.ofInt_toInt hk1]
        omega
      rw [hacc] at h
      obtain ⟨hst, hlen⟩ := ih (k + 1) st hk1 h
      refine ⟨?_, by simp only [_root_.List.length_cons]; omega⟩
      rw [hst]
      congr 1
      simp only [_root_.List.length_cons]
      omega

/-- The product loop is the volume, on naturals whose volume fits: every
prefix product is below the volume, as the axes are positive. -/
theorem volume_loop_eq (l : _root_.List Nat)
    (hpos : ∀ x ∈ l, 0 < x) :
    ∀ (acc : Nat), 0 < acc → acc < 2 ^ 63 → acc * Model.volume l < 2 ^ 63 →
      forIn (ints l) (AInt.ofInt acc)
        (fun s __s => do
          let __x ← Agentica.AInt.mul __s s
          pure (ForInStep.yield __x)) =
        pure (AInt.ofInt (((acc * Model.volume l : Nat) : Int))) := by
  induction l with
  | nil =>
    intro acc _ _ _
    simp [ints, Model.volume]
  | cons x xs ih =>
    intro acc haccpos hacc hvol
    have hxspos : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (by simp [hy])
    have hvolxs : 0 < Model.volume xs := by
      rw [Model.volume]
      exact List.prod_pos_iff_forall_pos_nat.mpr hxspos
    have e : acc * Model.volume (x :: xs) = (acc * x) * Model.volume xs := by
      simp only [Model.volume, _root_.List.prod_cons, Nat.mul_assoc]
    have hxlt : x < 2 ^ 63 := by
      have hle : x ≤ acc * Model.volume (x :: xs) := by
        rw [e]
        have h1 := Nat.le_mul_of_pos_left x haccpos
        have h2 := Nat.le_mul_of_pos_right (acc * x) hvolxs
        omega
      omega
    have hmul : acc * x < 2 ^ 63 := by
      have hle : acc * x ≤ acc * Model.volume (x :: xs) := by
        rw [e]
        exact Nat.le_mul_of_pos_right _ hvolxs
      omega
    rw [show ints (x :: xs) = AInt.ofInt x :: ints xs from rfl, _root_.List.forIn_cons]
    simp only [AInt.mul_ofNat hacc hxlt hmul, pure, Except.pure, Bind.bind, Except.bind]
    have hih := ih hxspos (acc * x) (Nat.mul_pos haccpos (hpos x (by simp))) hmul (by
      rw [← e]
      exact hvol)
    refine hih.trans ?_
    congr 1
    congr 1
    congr 1
    simp only [Model.volume, _root_.List.prod_cons]
    exact Nat.mul_assoc _ _ _

/-- The translated `offset_volume` is the hand model's volume where it fits. -/
theorem volume_eq (s : _root_.List Nat) (hpos : ∀ x ∈ s, 0 < x)
    (hv : Model.volume s < 2 ^ 63) :
    Laws.offset_volume (ints s) = pure (AInt.ofInt (((Model.volume s : Nat) : Int))) := by
  unfold Laws.offset_volume
  dsimp only
  have h := volume_loop_eq s hpos 1 (by decide) (by decide) (by simpa using hv)
  simpa using h

/-- Bounds at every position, with equal lengths, are the box. -/
theorem inBox_of_forall : ∀ {s i : _root_.List Nat}, i.length = s.length →
    (∀ t (ht : t < s.length) (hi : t < i.length), i[t]'hi < s[t]'ht) →
    Model.InBox i s := by
  intro s
  induction s with
  | nil =>
    intro i hlen _
    cases i with
    | nil => exact Model.InBox.nil
    | cons _ _ => simp at hlen
  | cons s0 s ih =>
    intro i hlen h
    cases i with
    | nil => simp at hlen
    | cons i0 i =>
      refine Model.InBox.cons ?_ (ih (by simpa using hlen) ?_)
      · exact h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      · intro t ht hi
        exact h (t + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hi)

/-- The product of the signed values of `ints s` is the volume, as a signed
value. -/
theorem prod_map_toInt_ints (s : _root_.List Nat) (h : ∀ n ∈ s, n < 2 ^ 63) :
    ((ints s).map fun a => a.bits.toInt).prod = ((Model.volume s : Nat) : Int) := by
  induction s with
  | nil => simp [ints, Model.volume]
  | cons x xs ih =>
    have hx : x < 2 ^ 63 := h x (by simp)
    have hxs : ∀ y ∈ xs, y < 2 ^ 63 := fun y hy => h y (by simp [hy])
    have e : (ints (x :: xs)).map (fun a => a.bits.toInt) =
        (AInt.ofInt x).bits.toInt :: (ints xs).map (fun a => a.bits.toInt) := rfl
    rw [e]
    simp only [_root_.List.prod_cons, Model.volume, _root_.List.prod_cons]
    rw [AInt.ofInt_toInt hx, ih hxs]
    simp [Model.volume]

/-- The law of `ml/shape_laws.agc` under its precondition, as the translator
wrote it. -/
theorem offset_in_range_law_holds : Laws.offset_in_range_law := by
  intro S I h
  unfold Laws.offset_valid at h
  dsimp only at h
  cases hne : Agentica.AInt.ne (Agentica.List.size S) (Agentica.List.size I) with
  | true =>
    simp only [hne, ↓reduceIte] at h
    cases h
  | false =>
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have hsize : (Agentica.List.size S).bits.toInt =
        (Agentica.List.size I).bits.toInt := by
      by_cases hcon : (Agentica.List.size S).bits.toInt =
          (Agentica.List.size I).bits.toInt
      · exact hcon
      · exfalso
        have hne2 := (AInt.ne_iff _ _).mpr hcon
        rw [hne] at hne2
        cases hne2
    obtain ⟨st, hloop1, hrest⟩ := bind_eq_pure h
    obtain ⟨axis2, hloop2, hfinal⟩ := bind_eq_pure hrest
    have hfin : (if st.1 = true then Agentica.AInt.ge st.2.1 (AInt.ofInt 1)
        else false) = true := by
      simpa only [pure, Except.pure, Except.ok.injEq] using hfinal
    have hst1 : st.1 = true := by
      cases h1st : st.1 with
      | true => rfl
      | false => simp [h1st] at hfin
    have hvolge : Agentica.AInt.ge st.2.1 (AInt.ofInt 1) = true := by
      simp only [hst1, ↓reduceIte] at hfin
      exact hfin
    have hvol1 : 1 ≤ st.2.1.bits.toInt := by
      have hge := (AInt.ge_iff st.2.1 (AInt.ofInt 1)).mp hvolge
      rwa [show (AInt.ofInt 1).bits.toInt = 1 from by decide] at hge
    -- the step of the first loop, classified
    have hf : ∀ (s : AInt) (flag : Bool) (vol axis : AInt),
        (∃ e, (fun s __s => do
          let item ← Agentica.List.at I __s.snd.snd
          let __x ← Agentica.AInt.mul __s.snd.fst s
          let __x_1 ← Agentica.AInt.add __s.snd.snd (AInt.ofInt 1)
          pure (ForInStep.yield
            ((if (if __s.fst = true then Agentica.AInt.ge item (AInt.ofInt 0)
              else false) = true then Agentica.AInt.lt item s else false), __x, __x_1)))
          s (flag, vol, axis) = .error e) ∨
        ∃ item vol' axis',
          Agentica.List.at I axis = pure item ∧
          AInt.mul vol s = pure vol' ∧
          AInt.add axis (AInt.ofInt 1) = pure axis' ∧
          (fun s __s => do
            let item ← Agentica.List.at I __s.snd.snd
            let __x ← Agentica.AInt.mul __s.snd.fst s
            let __x_1 ← Agentica.AInt.add __s.snd.snd (AInt.ofInt 1)
            pure (ForInStep.yield
              ((if (if __s.fst = true then Agentica.AInt.ge item (AInt.ofInt 0)
                else false) = true then Agentica.AInt.lt item s else false), __x, __x_1)))
            s (flag, vol, axis) = pure (ForInStep.yield
              ((if (if flag = true then AInt.ge item (AInt.ofInt 0) else false) = true
                then AInt.lt item s else false), vol', axis')) := by
      intro s flag vol axis
      cases hat : Agentica.List.at I axis with
      | error e =>
        exact .inl ⟨e, by simp only [hat, Bind.bind, Except.bind]⟩
      | ok item =>
        cases hmul : AInt.mul vol s with
        | error e =>
          exact .inl ⟨e, by simp only [hat, hmul, Bind.bind, Except.bind]⟩
        | ok vol' =>
          cases hadd : AInt.add axis (AInt.ofInt 1) with
          | error e =>
            exact .inl ⟨e, by simp only [hat, hmul, hadd, Bind.bind, Except.bind]⟩
          | ok axis' =>
            exact .inr ⟨item, vol', axis', rfl, rfl, rfl,
              by simp only [hat, hmul, hadd, Bind.bind, Except.bind, pure, Except.pure]⟩
    obtain ⟨haxis, hlenS, hvolprod, hbound⟩ :=
      loop1_true (I := I) hf S I 0 1 true (AInt.ofInt 1) st
        (by simp) (by decide) (by decide) hloop1
    have hlenS' : S.length < 2 ^ 63 := by simpa using hlenS
    have haxis' : st.2.2 = AInt.ofInt (((S.length : Nat) : Int)) := by
      rw [haxis]
      congr 1
      omega
    rw [haxis'] at hloop2
    have hg : ∀ (x acc : AInt),
        (∃ e, (fun x __s => do
            let __x ← Agentica.AInt.add __s (AInt.ofInt 1)
            pure (ForInStep.yield __x)) x acc = .error e) ∨
        ∃ acc', (fun x __s => do
            let __x ← Agentica.AInt.add __s (AInt.ofInt 1)
            pure (ForInStep.yield __x)) x acc = pure (ForInStep.yield acc') ∧
          AInt.add acc (AInt.ofInt 1) = pure acc' := by
      intro x acc
      cases hadd : AInt.add acc (AInt.ofInt 1) with
      | error e =>
        exact .inl ⟨e, by simp only [hadd, Bind.bind, Except.bind]⟩
      | ok acc' =>
        exact .inr ⟨acc', by simp only [hadd, Bind.bind, Except.bind, pure, Except.pure],
          rfl⟩
    obtain ⟨-, hsum⟩ := count_true hg I S.length axis2 hlenS' hloop2
    obtain ⟨-, hball⟩ := hbound hst1
    have hlenI : I.length < 2 ^ 63 := by omega
    have hleneq : S.length = I.length := by
      have hs1 := Agentica.List.size_toInt S hlenS'
      have hs2 := Agentica.List.size_toInt I hlenI
      omega
    have hnnI : ∀ a ∈ I, 0 ≤ a.bits.toInt := by
      intro a ha
      obtain ⟨t, ht, hat⟩ := _root_.List.mem_iff_getElem.mp ha
      rw [← hat]
      exact (hball t (by omega) ht).1
    have hnnS : ∀ a ∈ S, 0 ≤ a.bits.toInt := by
      intro a ha
      obtain ⟨t, ht, hat⟩ := _root_.List.mem_iff_getElem.mp ha
      rw [← hat]
      obtain ⟨hb1, hb2⟩ := hball t ht (by omega)
      omega
    have e : ∀ l : _root_.List AInt, (∀ a ∈ l, 0 ≤ a.bits.toInt) →
        l = ints (l.map fun a => a.bits.toInt.toNat) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [ints, _root_.List.map_cons, _root_.List.map_map] at ih ⊢
        rw [← (AInt.eq_ofInt_toNat a (hl a (by simp))).2]
        congr 1
        exact ih (fun s hs => hl s (by simp [hs]))
    have hS : S = ints (S.map fun a => a.bits.toInt.toNat) := e S hnnS
    have hI : I = ints (I.map fun a => a.bits.toInt.toNat) := e I hnnI
    have hInBox : Model.InBox (I.map fun a => a.bits.toInt.toNat)
        (S.map fun a => a.bits.toInt.toNat) := by
      apply inBox_of_forall
      · simp only [_root_.List.length_map]
        omega
      · intro t ht hi
        simp only [_root_.List.length_map] at ht hi
        have hb := hball t ht hi
        simp only [_root_.List.getElem_map]
        omega
    have hentry : ∀ n ∈ S.map (fun a => a.bits.toInt.toNat), n < 2 ^ 63 := by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := _root_.List.mem_map.mp hn
      exact (AInt.eq_ofInt_toNat a (hnnS a ha)).1
    have hvol : Model.volume (S.map fun a => a.bits.toInt.toNat) < 2 ^ 63 := by
      have hprod : ((Model.volume (S.map fun a => a.bits.toInt.toNat) : Nat) : Int) =
          st.2.1.bits.toInt := by
        rw [← prod_map_toInt_ints _ hentry, ← hS, hvolprod]
        simp
      have hlt := st.2.1.bits.toInt_lt
      rw [← hprod] at hlt
      exact_mod_cast hlt
    have hoff := offset_eq (S.map fun a => a.bits.toInt.toNat)
      (I.map fun a => a.bits.toInt.toNat) hInBox hvol
      (by simp only [_root_.List.length_map]; omega)
    have hvol2 := volume_eq (S.map fun a => a.bits.toInt.toNat)
      (Model.InBox.pos hInBox) hvol
    have hlt : Model.offset (S.map fun a => a.bits.toInt.toNat)
        (I.map fun a => a.bits.toInt.toNat) <
        Model.volume (S.map fun a => a.bits.toInt.toNat) :=
      Model.offset_lt hInBox
    have hofflt : Model.offset (S.map fun a => a.bits.toInt.toNat)
        (I.map fun a => a.bits.toInt.toNat) < 2 ^ 63 := Nat.lt_trans hlt hvol
    have hg2 : AInt.ge
        (AInt.ofInt (((Model.offset (S.map fun a => a.bits.toInt.toNat)
          (I.map fun a => a.bits.toInt.toNat) : Nat) : Int))) (AInt.ofInt 0) = true := by
      rw [ge_zero_iff]
      simp [AInt.ofInt_toInt hofflt]
    have hl : AInt.lt
        (AInt.ofInt (((Model.offset (S.map fun a => a.bits.toInt.toNat)
          (I.map fun a => a.bits.toInt.toNat) : Nat) : Int)))
        (AInt.ofInt (((Model.volume (S.map fun a => a.bits.toInt.toNat) : Nat) : Int))) =
        true := by
      rw [AInt.lt_iff, AInt.ofInt_toInt hofflt, AInt.ofInt_toInt hvol]
      exact_mod_cast hlt
    rw [hS, hI]
    simp only [Laws.offset_in_range, hoff, hvol2, pure, Except.pure, Bind.bind,
      Except.bind, hg2, hl]
    rfl
/-- The witness of `ml/shape_laws.agc`, as the translator wrote it: the empty
shape and index satisfy the precondition, so the implication above is not
vacuous. -/
theorem offset_in_range_law_witness_holds : Laws.offset_in_range_law_witness := by
  refine ⟨[], [], ?_⟩
  rfl

/-- The same implication without the `Prop` the translator wrote: it is what
the proof above gives, and it keeps the statement readable to a reader of
the law alone. -/
theorem offset_in_range_true_of_valid (shape index : _root_.List AInt)
    (h : Laws.offset_valid shape index = .ok true) :
    Laws.offset_in_range shape index = .ok true :=
  offset_in_range_law_holds shape index h

/-- The same witness without the `Prop` the translator wrote. -/
theorem offset_valid_witness :
    ∃ shape index : _root_.List AInt, Laws.offset_valid shape index = .ok true :=
  offset_in_range_law_witness_holds

end Agentica.Ml.Tensor.ShapeRules.Proofs
