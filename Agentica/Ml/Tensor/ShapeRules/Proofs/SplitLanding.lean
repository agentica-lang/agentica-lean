import Agentica.Ml.Tensor.ShapeRules.Proofs.OffsetRange

/-!
# The law `split_landing_keeps_device`

ml's `split_landing` (`tensor/src/shape_rules.agc`, ml#590) picks the axis of
`to` on which a reshape of `from` keeps a split of `from` along `axis` over
`parts` devices: the StableHLO emitter then reshapes each device's part on its
own, in Shardy's `manual_computation`. If it picks a wrong axis, each device
reshapes the wrong slice, and the numbers are wrong with no error.

`ml/shape_laws.agc` states the law that every element stays on its device:
where `split_landing_valid` holds (two shapes with no empty axis and one
volume that fits in an `Int`, an element `i` of it, and a split that
`split_landing` does not refuse at once), an answer `at ≥ 0` puts element
`i` on the same device along `at` of `to` as along `axis` of `from`
(`split_holder`, the `holder` of ml's test). ml's test checks six reshapes;
this proof covers every one.

The proof reads the precondition backwards to lists of naturals
(`of_split_landing_valid`), shows that the translated `split_landing` is the
model `landing` (`split_landing_eq`), that an answer `j ≥ 0` of the model
has as many elements before axis `j` of `to` as before `axis` of `from`, and
splits `to[j]` evenly (`landing_spec`), and that `split_holder` is
`i % W / (W / parts)`, where `W` is the volume from the split axis on
(`split_holder_eq`, `holder_flat`). Both volumes agree, so `W` is the same
on both sides.

Without the checks of `split_landing` that both lengths split evenly the law
is false: `[2, 3, 2]` to `[2, 6]` along axis 1 over 2 devices would land on
axis 1 and move element 2 from device 1 to device 0 (`unchecked_moves`).
`scripts/lawtest.py --self-test` runs that mutant on the VM, and one without
the check that `to[j]` splits evenly.

Two steps from this law to the emitted program are not proved here. First,
that each device holds the same elements before and after the reshape is
enough for the reshape of each device's block to be its part of the global
reshape: this takes the order of the elements in a block to be the global
row-major order kept to that block. Second, the in and out shardings of
`reshaped` (`per_value(some(axis))` in `tensor/src/stablehlo/lines.agc`) are
taken to be Shardy's even split of the axis in `parts` blocks, the split
`split_holder` computes.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-! ## Products of shapes -/

theorem volume_append (a b : _root_.List Nat) :
    Model.volume (a ++ b) = Model.volume a * Model.volume b := by
  simp [Model.volume, _root_.List.prod_append]

theorem volume_split (l : _root_.List Nat) (k : Nat) :
    Model.volume l = Model.volume (l.take k) * Model.volume (l.drop k) := by
  rw [← volume_append, _root_.List.take_append_drop]

theorem volume_drop (l : _root_.List Nat) (k : Nat) (hk : k < l.length) :
    Model.volume (l.drop k) = l[k] * Model.volume (l.drop (k + 1)) := by
  simp only [Model.volume]
  rw [_root_.List.drop_eq_getElem_cons hk, _root_.List.prod_cons]

theorem volume_take_succ (l : _root_.List Nat) (k : Nat) (hk : k < l.length) :
    Model.volume (l.take (k + 1)) = Model.volume (l.take k) * l[k] := by
  rw [_root_.List.take_add_one, volume_append, _root_.List.getElem?_eq_getElem hk]
  simp [Model.volume]

theorem volume_pos (l : _root_.List Nat) (h : ∀ x ∈ l, 0 < x) : 0 < Model.volume l :=
  _root_.List.prod_pos_iff_forall_pos_nat.mpr h

theorem volume_drop_le (l : _root_.List Nat) (h : ∀ x ∈ l, 0 < x) (k : Nat) :
    Model.volume (l.drop k) ≤ Model.volume l := by
  have hp := volume_pos (l.take k) (fun x hx => h x (_root_.List.mem_of_mem_take hx))
  rw [volume_split l k]
  exact Nat.le_mul_of_pos_left _ hp

/-- The device of element `I` along axis `a` over `p` devices, as `split_holder`
computes it, is `I % W / (W / p)`, with `W` the volume from axis `a` on, when
`p` divides `S[a]`. -/
theorem holder_flat (S : _root_.List Nat) (a p I : Nat) (ha : a < S.length) (hp : 0 < p)
    (hd : S[a] % p = 0) :
    I / Model.volume (S.drop (a + 1)) % S[a] / (S[a] / p) =
      I % Model.volume (S.drop a) / (Model.volume (S.drop a) / p) := by
  rw [volume_drop S a ha]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hd
  generalize Model.volume (S.drop (a + 1)) = R
  rw [hq, Nat.mul_div_cancel_left q hp, ← Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul,
    Nat.mul_assoc, Nat.mul_div_cancel_left _ hp, Nat.mul_comm R (p * q), Nat.mul_comm R q, Nat.mul_assoc]

/-! ## The loops -/

theorem eq_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    AInt.eq (AInt.ofInt a) (AInt.ofInt b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [AInt.eq_iff, AInt.ofInt_toInt ha, AInt.ofInt_toInt hb, decide_eq_true_eq]
  omega

/-- `a...n` of naturals, as the values the loop walks. -/
theorem exclusive_ofNat (a n : Nat) (ha : a < 2 ^ 63) (hn : n < 2 ^ 63) :
    Range.exclusive (AInt.ofInt a) (AInt.ofInt n) =
      (_root_.List.range' a (n - a)).map fun k : Nat => AInt.ofInt k := by
  simp only [Range.exclusive, AInt.ofInt_toInt ha, AInt.ofInt_toInt hn]
  rw [_root_.List.range'_eq_map_range, _root_.List.map_map,
    show ((n : Int) - a).toNat = n - a by omega]
  congr 1

/-- A loop that multiplies the items `j`, ..., `j + m - 1` of `S` into its
state: the prefix product of `split_landing` and the suffix product of
`split_holder`. -/
theorem prod_loop (S : _root_.List Nat) (hS : ∀ x ∈ S, 0 < x)
    (f : AInt → AInt → M (ForInStep AInt))
    (hf : ∀ k (hk : k < S.length) (a : Nat), a * S[k] < 2 ^ 63 →
      f (AInt.ofInt k) (AInt.ofInt a) = pure (.yield (AInt.ofInt ((a * S[k] : Nat) : Int)))) :
    ∀ m j (acc : Nat), j + m ≤ S.length → acc * Model.volume ((S.drop j).take m) < 2 ^ 63 →
      forIn ((_root_.List.range' j m).map fun k : Nat => AInt.ofInt k) (AInt.ofInt acc) f =
        pure (AInt.ofInt ((acc * Model.volume ((S.drop j).take m) : Nat) : Int)) := by
  intro m
  induction m with
  | zero =>
    intro j acc _ _
    simp [Model.volume]
  | succ m ih =>
    intro j acc hjm hv
    have hj : j < S.length := by omega
    have e : (S.drop j).take (m + 1) = S[j] :: (S.drop (j + 1)).take m := by
      rw [_root_.List.drop_eq_getElem_cons hj]; rfl
    have hrest : 0 < Model.volume ((S.drop (j + 1)).take m) :=
      volume_pos _ (fun x hx => hS x
        (_root_.List.mem_of_mem_drop (_root_.List.mem_of_mem_take hx)))
    have hv' : acc * (S[j] * Model.volume ((S.drop (j + 1)).take m)) < 2 ^ 63 := by
      rw [e] at hv; simpa only [Model.volume, _root_.List.prod_cons] using hv
    have hstep : acc * S[j] < 2 ^ 63 := by
      have := Nat.le_mul_of_pos_right (acc * S[j]) hrest
      rw [Nat.mul_assoc] at this
      omega
    rw [e, _root_.List.range'_succ, _root_.List.map_cons, _root_.List.forIn_cons, hf j hj acc hstep]
    simp only [pure, Except.pure, bind, Except.bind]
    have := ih (j + 1) (acc * S[j]) (by omega) (by rw [Nat.mul_assoc]; exact hv')
    simp only [pure, Except.pure] at this
    rw [this]
    simp only [Model.volume, _root_.List.prod_cons, Nat.mul_assoc]

/-- The model of the second loop of `split_landing`: from axis `j` of `to`,
with `held` elements before it, the first axis longer than 1 where `held`
reaches `lead`, when `parts` divides it; -1 otherwise. -/
def landing (lead p : Nat) : _root_.List Nat → Nat → Nat → Int
  | [], _, _ => -1
  | x :: xs, j, held =>
    if held = lead ∧ 1 < x then (if x % p = 0 then (j : Int) else -1)
    else if lead < held * x then -1 else landing lead p xs (j + 1) (held * x)

/-- One step of that loop, on the state `(none, held)`. -/
def landingStep (lead p j held x : Nat) : ForInStep (Option AInt × AInt) :=
  if held = lead ∧ 1 < x then
    .done (some (if x % p = 0 then AInt.ofInt j else AInt.ofInt (-1)), AInt.ofInt held)
  else if lead < held * x then .done (some (AInt.ofInt (-1)), AInt.ofInt ((held * x : Nat) : Int))
  else .yield (none, AInt.ofInt ((held * x : Nat) : Int))

theorem landing_loop (T : _root_.List Nat) (lead p : Nat)
    (f : AInt → Option AInt × AInt → M (ForInStep (Option AInt × AInt)))
    (hf : ∀ j (hj : j < T.length),
      f (AInt.ofInt j) (none, AInt.ofInt (Model.volume (T.take j))) =
        pure (landingStep lead p j (Model.volume (T.take j)) T[j]))
    (k : Option AInt × AInt → M AInt) (hk1 : ∀ v s, k (some v, s) = pure v)
    (hk2 : ∀ s, k (none, s) = pure (AInt.ofInt (-1))) :
    ∀ m j, j + m = T.length →
      (forIn ((_root_.List.range' j m).map fun n : Nat => AInt.ofInt n)
          (none, AInt.ofInt (Model.volume (T.take j))) f >>= k) =
        pure (AInt.ofInt (landing lead p (T.drop j) j (Model.volume (T.take j)))) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have : T.drop j = [] := by simp; omega
    rw [this]
    simp only [_root_.List.range'_zero, _root_.List.map_nil, _root_.List.forIn_nil, landing]
    exact hk2 _
  | succ m ih =>
    intro j hj
    have hjl : j < T.length := by omega
    rw [_root_.List.drop_eq_getElem_cons hjl, _root_.List.range'_succ, _root_.List.map_cons,
      _root_.List.forIn_cons, hf j hjl]
    simp only [landingStep, landing]
    by_cases h1 : Model.volume (T.take j) = lead ∧ 1 < T[j]
    · simp only [h1, and_self, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      rw [hk1]
      by_cases h2 : T[j] % p = 0 <;> simp [h2, pure, Except.pure]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : lead < Model.volume (T.take j) * T[j]
      · simp only [h2, ↓reduceIte, pure, Except.pure, bind, Except.bind]
        exact hk1 _ _
      · simp only [h2, ↓reduceIte, pure, Except.pure, bind, Except.bind]
        have := ih (j + 1) (by omega)
        rw [volume_take_succ T j hjl] at this
        simpa only [bind, Except.bind, pure, Except.pure] using this

/-- An answer `j ≥ 0` of the model: as many elements before axis `j` of `to`
as `lead`, and `p` divides `to[j]`. -/
theorem landing_spec (lead p : Nat) (T : _root_.List Nat) :
    ∀ m j, j + m = T.length →
      0 ≤ landing lead p (T.drop j) j (Model.volume (T.take j)) →
        ∃ jj : Nat, landing lead p (T.drop j) j (Model.volume (T.take j)) = jj ∧
          ∃ h : jj < T.length, Model.volume (T.take jj) = lead ∧ T[jj] % p = 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj h
    have : T.drop j = [] := by simp; omega
    rw [this] at h
    simp [landing] at h
  | succ m ih =>
    intro j hj h
    have hjl : j < T.length := by omega
    rw [_root_.List.drop_eq_getElem_cons hjl] at h ⊢
    simp only [landing] at h ⊢
    by_cases h1 : Model.volume (T.take j) = lead ∧ 1 < T[j]
    · by_cases h2 : T[j] % p = 0
      · simp only [h1, and_self, ↓reduceIte, h2]
        exact ⟨j, rfl, hjl, h1.1, h2⟩
      · simp [h1, h2] at h
    · by_cases h2 : lead < Model.volume (T.take j) * T[j]
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte] at h ⊢
        rw [← volume_take_succ T j hjl] at h ⊢
        exact ih (j + 1) (by omega) h

theorem landing_neg (lead p : Nat) :
    ∀ (T : _root_.List Nat) j held, landing lead p T j held < 0 → landing lead p T j held = -1 := by
  intro T
  induction T with
  | nil => intro j held _; rfl
  | cons x xs ih =>
    intro j held h
    unfold landing at h ⊢
    by_cases h1 : held = lead ∧ 1 < x
    · by_cases h2 : x % p = 0
      · simp only [h1, and_self, ↓reduceIte, h2] at h; omega
      · simp [h1, h2]
    · by_cases h2 : lead < held * x
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at h ⊢
        exact ih _ _ h

/-- `prod_loop` from axis 0, over any list and start equal to its form. -/
theorem prod_loop0 (S : _root_.List Nat) (hS : ∀ x ∈ S, 0 < x)
    (f : AInt → AInt → M (ForInStep AInt))
    (hf : ∀ k (hk : k < S.length) (a : Nat), a * S[k] < 2 ^ 63 →
      f (AInt.ofInt k) (AInt.ofInt a) = pure (.yield (AInt.ofInt ((a * S[k] : Nat) : Int))))
    (m : Nat) (hm : m ≤ S.length) (hv : Model.volume (S.take m) < 2 ^ 63) (xs : _root_.List AInt)
    (hxs : xs = (_root_.List.range' 0 m).map fun k : Nat => AInt.ofInt k) (init : AInt)
    (hinit : init = AInt.ofInt 1) :
    forIn xs init f = pure (AInt.ofInt ((Model.volume (S.take m) : Nat) : Int)) := by
  subst hxs hinit
  have := prod_loop S hS f hf m 0 1 (by omega) (by simpa using hv)
  simpa using this

/-- `landing_loop` from axis 0, over any list and start equal to its form. -/
theorem landing_loop0 (T : _root_.List Nat) (lead p : Nat)
    (f : AInt → Option AInt × AInt → M (ForInStep (Option AInt × AInt)))
    (hf : ∀ j (hj : j < T.length),
      f (AInt.ofInt j) (none, AInt.ofInt (Model.volume (T.take j))) =
        pure (landingStep lead p j (Model.volume (T.take j)) T[j]))
    (k : Option AInt × AInt → M AInt) (hk1 : ∀ v s, k (some v, s) = pure v)
    (hk2 : ∀ s, k (none, s) = pure (AInt.ofInt (-1))) (xs : _root_.List AInt)
    (hxs : xs = (_root_.List.range' 0 T.length).map fun k : Nat => AInt.ofInt k) (init : AInt)
    (hinit : init = AInt.ofInt 1) :
    (forIn xs (none, init) f >>= k) = pure (AInt.ofInt (landing lead p T 0 1)) := by
  subst hxs hinit
  have := landing_loop T lead p f hf k hk1 hk2 T.length 0 (by omega)
  simpa [Model.volume] using this

/-! ## The translated functions -/

theorem at_ints (S : _root_.List Nat) (k : Nat) (hk : k < S.length) (hl : S.length < 2 ^ 63) :
    List.at (ints S) (AInt.ofInt k) = pure (AInt.ofInt (S[k] : Int)) := by
  rw [List.at_ofInt (ints S) k (by simp [ints]; omega) (by simp [ints]; omega)]
  simp [ints]
  rfl

/-- The step of both product loops, as the translator writes it. -/
theorem mul_step (S : _root_.List Nat) (hS : ∀ x ∈ S, 0 < x) (hb : ∀ x ∈ S, x < 2 ^ 63)
    (hl : S.length < 2 ^ 63) (k : Nat)
    (hk : k < S.length) (a : Nat) (h : a * S[k] < 2 ^ 63) :
    (do
      let t ← List.at (ints S) (AInt.ofInt k)
      let x ← AInt.mul (AInt.ofInt a) t
      pure (ForInStep.yield x) : M (ForInStep AInt)) =
      pure (.yield (AInt.ofInt ((a * S[k] : Nat) : Int))) := by
  have hk0 : 0 < S[k] := hS _ (_root_.List.getElem_mem hk)
  have ha : a < 2 ^ 63 := by
    have := Nat.le_mul_of_pos_right a hk0
    omega
  have hk63 : S[k] < 2 ^ 63 := hb _ (_root_.List.getElem_mem hk)
  rw [at_ints S k hk hl]
  simp only [pure_bind]
  rw [AInt.mul_ofNat ha hk63 h]
  simp only [pure_bind]

/-- The translated `split_holder` on a shape of naturals with no empty axis
whose volume fits, an axis inside it, and `p` dividing that axis. -/
theorem split_holder_eq (S : _root_.List Nat) (a p I : Nat) (hS : ∀ x ∈ S, 0 < x)
    (hbS : ∀ x ∈ S, x < 2 ^ 63) (hl : S.length < 2 ^ 63) (hv : Model.volume S < 2 ^ 63) (ha : a < S.length) (hp : 0 < p)
    (hp63 : p < 2 ^ 63) (hd : S[a] % p = 0) (hI : I < 2 ^ 63) :
    Laws.split_holder (ints S) (AInt.ofInt a) (AInt.ofInt p) (AInt.ofInt I) =
      pure (AInt.ofInt ((I % Model.volume (S.drop a) / (Model.volume (S.drop a) / p) : Nat) : Int)) := by
  have hR := volume_pos (S.drop (a + 1)) (fun x hx => hS x (_root_.List.mem_of_mem_drop hx))
  have hRle : Model.volume (S.drop (a + 1)) ≤ Model.volume S := volume_drop_le S hS (a + 1)
  have hSa0 : 0 < S[a] := hS _ (_root_.List.getElem_mem ha)
  have hSa : S[a] < 2 ^ 63 := Nat.lt_of_le_of_lt (Model.le_volume S hS a ha) hv
  have hq : 0 < S[a] / p := Nat.div_pos (Nat.le_of_dvd hSa0 (Nat.dvd_of_mod_eq_zero hd)) hp
  have htake : (S.drop (a + 1)).take (S.length - (a + 1)) = S.drop (a + 1) :=
    _root_.List.take_of_length_le (by simp)
  rw [← holder_flat S a p I ha hp hd]
  unfold Laws.split_holder
  dsimp only
  rw [show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl, AInt.add_ofNat (by omega)]
  simp only [pure_bind]
  rw [size_ints, exclusive_ofNat (a + 1) S.length (by omega) hl,
    prod_loop S hS _ (fun k hk b hb => mul_step S hS hbS hl k hk b hb) (S.length - (a + 1)) (a + 1) 1
      (by omega) (by rw [htake]; omega)]
  simp only [pure_bind, htake, Nat.one_mul]
  have hIR : I / Model.volume (S.drop (a + 1)) < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hI
  rw [AInt.div_ofNat hI (by omega) (by omega)]
  simp only [pure_bind]
  rw [at_ints S a ha hl]
  simp only [pure_bind]
  rw [AInt.mod_ofNat hIR hSa (by omega)]
  simp only [pure_bind]
  rw [AInt.div_ofNat hSa hp63 (by omega)]
  simp only [pure_bind]
  rw [AInt.div_ofNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hIR)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hSa) (by omega)]

theorem gt_one_ofNat {a : Nat} (ha : a < 2 ^ 63) :
    AInt.gt (AInt.ofInt a) (AInt.ofInt 1) = decide (1 < a) := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [AInt.ofInt_toInt ha, h1]
  omega

/-- The translated `split_landing` is the model, on shapes of naturals with no
empty axis whose volumes fit, an axis inside `from` and at least one part. -/
theorem split_landing_eq (F T : _root_.List Nat) (a p : Nat) (hF : ∀ x ∈ F, 0 < x)
    (hbF : ∀ x ∈ F, x < 2 ^ 63) (hT : ∀ x ∈ T, 0 < x) (hbT : ∀ x ∈ T, x < 2 ^ 63)
    (hlF : F.length < 2 ^ 63) (hlT : T.length < 2 ^ 63) (hvF : Model.volume F < 2 ^ 63)
    (hvT : Model.volume T < 2 ^ 63) (ha : a < F.length) (hp : 0 < p) (hp63 : p < 2 ^ 63) :
    ShapeRules.split_landing (ints F) (ints T) (AInt.ofInt a) (AInt.ofInt p) =
      pure (AInt.ofInt (if F[a] % p = 0 then landing (Model.volume (F.take a)) p T 0 1 else -1)) := by
  have hFa : F[a] < 2 ^ 63 := hbF _ (_root_.List.getElem_mem ha)
  have hlead : Model.volume (F.take a) ≤ Model.volume F := Model.volume_take_le F hF a
  have hmod : F[a] % p < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hFa
  unfold ShapeRules.split_landing
  dsimp only
  rw [lt_one_ofNat hp63, lt_zero_ofNat (show a < 2 ^ 63 by omega), size_ints, ge_ofNat (by omega) hlF]
  have hg : decide (F.length ≤ a) = false := by simp; omega
  have hp1 : decide (p < 1) = false := by simp; omega
  simp only [hg, hp1, Bool.false_eq_true, ↓reduceIte]
  rw [at_ints F a ha hlF]
  simp only [pure_bind]
  rw [AInt.mod_ofNat hFa hp63 (by omega)]
  simp only [pure_bind]
  rw [ne_zero_ofNat hmod]
  by_cases hd : F[a] % p = 0
  · simp only [hd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [prod_loop0 F hF _ (fun k hk b hb => mul_step F hF hbF hlF k hk b hb) a (by omega)
      (by omega) _ (by rw [Range.exclusive_zero a (by omega), _root_.List.range_eq_range']) _ rfl]
    simp only [pure_bind]
    rw [landing_loop0 T (Model.volume (F.take a)) p _ ?_ _ (fun _ _ => rfl) (fun _ => rfl) _
      (by rw [size_ints, Range.exclusive_zero T.length hlT, _root_.List.range_eq_range']) _ rfl]
    intro j hj
    have hTj : T[j] < 2 ^ 63 := hbT _ (_root_.List.getElem_mem hj)
    have hheld : Model.volume (T.take j) ≤ Model.volume T := Model.volume_take_le T hT j
    have hnext : Model.volume (T.take j) * T[j] ≤ Model.volume T := by
      rw [← volume_take_succ T j hj]; exact Model.volume_take_le T hT (j + 1)
    have hTjm : T[j] % p < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hTj
    dsimp only
    simp only [eq_ofNat (Nat.lt_of_le_of_lt hheld hvT) (Nat.lt_of_le_of_lt hlead hvF),
      at_ints T j hj hlT, pure_bind, gt_one_ofNat hTj, AInt.mod_ofNat hTj hp63 (by omega),
      ne_zero_ofNat hTjm, AInt.mul_ofNat (Nat.lt_of_le_of_lt hheld hvT) hTj (by omega),
      gt_ofNat (show Model.volume (T.take j) * T[j] < 2 ^ 63 by omega)
        (Nat.lt_of_le_of_lt hlead hvF), neg_one]
    unfold landingStep
    generalize Model.volume (T.take j) = held at *
    generalize Model.volume (F.take a) = lead at *
    by_cases h1 : held = lead <;>
      by_cases h2 : 1 < T[j] <;> by_cases h3 : T[j] % p = 0 <;>
      by_cases h4 : lead < held * T[j] <;>
      simp [h1, h2, h3, h4] <;> split <;> rfl
  · simp only [hd, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, neg_one]

/-! ## The precondition, read backwards -/

/-- The loop of `split_landing_valid`: a run that does not answer `false`
saw no axis below 1, and counted the axes without an overflow. -/
theorem count_loop (g : AInt → Option Bool × AInt → M (ForInStep (Option Bool × AInt)))
    (hg : ∀ d s, g d (none, s) =
      if AInt.lt d (AInt.ofInt 1) = true then pure (.done (some false, s))
      else (do
        let c ← AInt.add s (AInt.ofInt 1)
        pure (.yield (none, c)))) :
    ∀ (l : _root_.List AInt) (k : Nat) (r : Option Bool × AInt), k < 2 ^ 63 →
      forIn l (none, AInt.ofInt k) g = pure r →
      r.1 = some false ∨
        (r.1 = none ∧ (∀ d ∈ l, AInt.lt d (AInt.ofInt 1) = false) ∧ k + l.length < 2 ^ 63) := by
  intro l
  induction l with
  | nil =>
    intro k r hk h
    simp only [_root_.List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    right
    simp [hk]
  | cons d ds ih =>
    intro k r hk h
    rw [_root_.List.forIn_cons, hg] at h
    by_cases hd : AInt.lt d (AInt.ofInt 1) = true
    · simp only [hd, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
      subst h
      left; rfl
    · have hf : AInt.lt d (AInt.ofInt 1) = false := by
        revert hd; cases AInt.lt d (AInt.ofInt 1) <;> simp
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : AInt.add (AInt.ofInt k) (AInt.ofInt 1) with
      | error e => simp only [hc, bind, Except.bind] at h; cases h
      | ok c =>
        simp only [hc, pure, Except.pure, bind, Except.bind] at h
        have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
        have hbits : c.bits.toInt = (k : Int) + 1 := by
          rw [add_bits hc, AInt.ofInt_toInt hk, h1]
        have hk1 : k + 1 < 2 ^ 63 := by
          have := c.bits.toInt_lt
          omega
        have hc' : c = AInt.ofInt ((k + 1 : Nat) : Int) := by
          apply AInt.ext_toInt
          rw [hbits, AInt.ofInt_toInt hk1]
          omega
        rw [hc'] at h
        rcases ih (k + 1) r hk1 h with h' | ⟨h1', h2', h3'⟩
        · exact Or.inl h'
        · refine Or.inr ⟨h1', ?_, by simp; omega⟩
          intro x hx
          simp only [_root_.List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hf
          · exact h2' x hx

/-- A list of `Int`s, none below 1, is `ints` of positive naturals. -/
theorem of_pos (l : _root_.List AInt) (h : ∀ d ∈ l, AInt.lt d (AInt.ofInt 1) = false) :
    ∃ L : _root_.List Nat, l = ints L ∧ (∀ x ∈ L, 0 < x) ∧ ∀ x ∈ L, x < 2 ^ 63 := by
  induction l with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨L, hL, hpos, hb⟩ := ih (fun x hx => h x (by simp [hx]))
    have hd := h d (by simp)
    have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
    have hd1 : 1 ≤ d.bits.toInt := by
      simp only [AInt.lt, h1, decide_eq_false_iff_not] at hd
      omega
    obtain ⟨hlt, hdeq⟩ := AInt.eq_ofInt_toNat d (by omega)
    refine ⟨d.bits.toInt.toNat :: L, ?_, ?_, ?_⟩
    · rw [hL]
      exact congrArg (· :: ints L) hdeq
    · intro x hx
      simp only [_root_.List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hpos x hx
    · intro x hx
      simp only [_root_.List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hlt
      · exact hb x hx

/-- The product loop of `offset_volume`, read backwards: a run that ends
multiplied without an overflow. -/
theorem mul_loop_ok (L : _root_.List Nat) (hb : ∀ x ∈ L, x < 2 ^ 63)
    (f : AInt → AInt → M (ForInStep AInt))
    (hf : ∀ d s, f d s = (do
      let x ← AInt.mul s d
      pure (ForInStep.yield x))) :
    ∀ (acc : Nat) (v : AInt), acc < 2 ^ 63 → forIn (ints L) (AInt.ofInt acc) f = pure v →
      acc * Model.volume L < 2 ^ 63 ∧ v = AInt.ofInt ((acc * Model.volume L : Nat) : Int) := by
  induction L with
  | nil =>
    intro acc v hacc h
    simp only [ints, _root_.List.map_nil, _root_.List.forIn_nil, pure, Except.pure,
      Except.ok.injEq] at h
    subst h
    simp [Model.volume, hacc]
  | cons x xs ih =>
    intro acc v hacc h
    have hx : x < 2 ^ 63 := hb x (by simp)
    rw [show ints (x :: xs) = AInt.ofInt x :: ints xs from rfl, _root_.List.forIn_cons, hf] at h
    cases hm : AInt.mul (AInt.ofInt acc) (AInt.ofInt x) with
    | error e => simp only [hm, bind, Except.bind] at h; cases h
    | ok c =>
      simp only [hm, pure, Except.pure, bind, Except.bind] at h
      have hbits : c.bits.toInt = (acc : Int) * x := by
        rw [mul_bits hm, AInt.ofInt_toInt hacc, AInt.ofInt_toInt hx]
      have hax : acc * x < 2 ^ 63 := by
        have := c.bits.toInt_lt
        have : ((acc * x : Nat) : Int) < 2 ^ 63 := by push_cast; omega
        omega
      have hc : c = AInt.ofInt ((acc * x : Nat) : Int) := by
        apply AInt.ext_toInt
        rw [hbits, AInt.ofInt_toInt hax]
        push_cast; rfl
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ih (fun y hy => hb y (by simp [hy])) (acc * x) v hax h
      simp only [Model.volume, _root_.List.prod_cons] at h1 h2 ⊢
      rw [← Nat.mul_assoc]
      exact ⟨h1, h2⟩

theorem offset_volume_ok (L : _root_.List Nat) (hb : ∀ x ∈ L, x < 2 ^ 63) (v : AInt)
    (h : Laws.offset_volume (ints L) = pure v) :
    Model.volume L < 2 ^ 63 ∧ v = AInt.ofInt ((Model.volume L : Nat) : Int) := by
  unfold Laws.offset_volume at h
  dsimp only at h
  obtain ⟨w, hw, hv⟩ := bind_eq_pure h
  have := mul_loop_ok L hb _ (fun _ _ => rfl) 1 w (by decide) hw
  simp only [Nat.one_mul] at this
  simp only [pure, Except.pure, Except.ok.injEq] at hv
  exact ⟨this.1, hv ▸ this.2⟩

/-- The precondition, read backwards: lists of positive naturals whose
lengths and volumes fit, one volume, an element of it, an axis inside `from`
and at least one part. -/
theorem of_split_landing_valid (f t : _root_.List AInt) (axis parts i : AInt)
    (h : Laws.split_landing_valid f t axis parts i = .ok true) :
    ∃ (F T : _root_.List Nat) (a p I : Nat), f = ints F ∧ t = ints T ∧ axis = AInt.ofInt a ∧
      parts = AInt.ofInt p ∧ i = AInt.ofInt I ∧ (∀ x ∈ F, 0 < x) ∧ (∀ x ∈ F, x < 2 ^ 63) ∧
      (∀ x ∈ T, 0 < x) ∧ (∀ x ∈ T, x < 2 ^ 63) ∧ F.length < 2 ^ 63 ∧ T.length < 2 ^ 63 ∧
      a < F.length ∧ 0 < p ∧ p < 2 ^ 63 ∧ Model.volume F < 2 ^ 63 ∧
      Model.volume F = Model.volume T ∧ I < Model.volume F := by
  unfold Laws.split_landing_valid at h
  dsimp only at h
  obtain ⟨r, hr, hk⟩ := bind_eq_pure (b := true) h
  rcases count_loop _ (fun _ _ => rfl) (List.plus f t) 0 r (by decide) hr with h1 | ⟨h1, hall, hlen⟩
  · obtain ⟨r1, r2⟩ := r
    simp only at h1
    subst h1
    simp only [pure, Except.pure, Except.ok.injEq] at hk
    cases hk
  obtain ⟨r1, r2⟩ := r
  simp only at h1
  subst h1
  simp only [List.plus, _root_.List.mem_append] at hall hlen
  obtain ⟨F, rfl, hF, hbF⟩ := of_pos f (fun d hd => hall d (Or.inl hd))
  obtain ⟨T, rfl, hT, hbT⟩ := of_pos t (fun d hd => hall d (Or.inr hd))
  have hlF : F.length < 2 ^ 63 := by simp [ints] at hlen; omega
  have hlT : T.length < 2 ^ 63 := by simp [ints] at hlen; omega
  dsimp only at hk
  rw [size_ints] at hk
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  by_cases hg : (if (if AInt.lt parts (AInt.ofInt 1) = true then true
      else AInt.lt axis (AInt.ofInt 0)) = true then true
      else AInt.ge axis (AInt.ofInt F.length)) = true
  · simp only [hg, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hk
    cases hk
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at hk
  have hp1 : 1 ≤ parts.bits.toInt := by
    refine Classical.byContradiction fun hc => hg ?_
    simp only [AInt.lt, h1]
    simp [show parts.bits.toInt < 1 by omega]
  have ha0 : 0 ≤ axis.bits.toInt := by
    refine Classical.byContradiction fun hc => hg ?_
    simp only [AInt.lt, h0, h1]
    simp [show axis.bits.toInt < 0 by omega]
  have haF : axis.bits.toInt < F.length := by
    refine Classical.byContradiction fun hc => hg ?_
    simp only [AInt.ge, AInt.ofInt_toInt hlF]
    simp [show (F.length : Int) ≤ axis.bits.toInt by omega]
  obtain ⟨hp63, hpe⟩ := AInt.eq_ofInt_toNat parts (by omega)
  obtain ⟨ha63, hae⟩ := AInt.eq_ofInt_toNat axis ha0
  obtain ⟨v1, hv1, hk⟩ := bind_eq_pure hk
  obtain ⟨v2, hv2, hk⟩ := bind_eq_pure hk
  obtain ⟨hvF, rfl⟩ := offset_volume_ok F hbF v1 hv1
  obtain ⟨hvT, rfl⟩ := offset_volume_ok T hbT v2 hv2
  simp only [pure, Except.pure, Except.ok.injEq] at hk
  have hc : AInt.eq (AInt.ofInt (Model.volume F : Int)) (AInt.ofInt (Model.volume T : Int)) = true ∧
      AInt.ge i (AInt.ofInt 0) = true ∧
      AInt.lt i (AInt.ofInt (Model.volume F : Int)) = true := by
    revert hk
    cases AInt.eq (AInt.ofInt (Model.volume F : Int)) (AInt.ofInt (Model.volume T : Int)) <;>
      cases AInt.ge i (AInt.ofInt 0) <;> cases AInt.lt i (AInt.ofInt (Model.volume F : Int)) <;> simp
  obtain ⟨he, hi0, hiv⟩ := hc
  rw [eq_ofNat hvF hvT] at he
  simp only [AInt.ge_iff, h0] at hi0
  simp only [AInt.lt_iff, AInt.ofInt_toInt hvF] at hiv
  obtain ⟨hI63, hie⟩ := AInt.eq_ofInt_toNat i hi0
  refine ⟨F, T, axis.bits.toInt.toNat, parts.bits.toInt.toNat, i.bits.toInt.toNat, rfl, rfl, hae, hpe,
    hie, hF, hbF, hT, hbT, hlF, hlT, by omega, by omega, hp63, hvF, by simpa using he, by omega⟩

/-! ## The law -/

/-- The law of `ml/shape_laws.agc` under its precondition, as the translator
wrote it: every element keeps its device. -/
theorem split_landing_keeps_device_law_holds : Laws.split_landing_keeps_device_law := by
  intro f t axis parts i h
  obtain ⟨F, T, a, p, I, rfl, rfl, rfl, rfl, rfl, hF, hbF, hT, hbT, hlF, hlT, ha, hp, hp63, hvF,
    hvv, hI⟩ := of_split_landing_valid _ _ _ _ _ h
  have hvT : Model.volume T < 2 ^ 63 := hvv ▸ hvF
  unfold Laws.split_landing_keeps_device
  rw [split_landing_eq F T a p hF hbF hT hbT hlF hlT hvF hvT ha hp hp63]
  simp only [pure_bind]
  have hm1 : AInt.lt (AInt.ofInt (-1)) (AInt.ofInt 0) = true := by decide
  by_cases hd : F[a] % p = 0
  · simp only [hd, ↓reduceIte]
    by_cases hr : 0 ≤ landing (Model.volume (F.take a)) p T 0 1
    · have := landing_spec (Model.volume (F.take a)) p T T.length 0 (by omega)
      have hv0 : Model.volume (T.take 0) = 1 := by simp [Model.volume]
      simp only [_root_.List.drop_zero, hv0] at this
      obtain ⟨jj, hjj, hjl, hlead, hmod⟩ := this hr
      rw [hjj, lt_zero_ofNat (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hI63 : I < 2 ^ 63 := by omega
      rw [split_holder_eq T jj p I hT hbT hlT hvT hjl hp hp63 hmod hI63]
      simp only [pure_bind]
      rw [split_holder_eq F a p I hF hbF hlF hvF ha hp hp63 hd hI63]
      simp only [pure_bind]
      have hlpos : 0 < Model.volume (F.take a) :=
        volume_pos _ (fun x hx => hF x (_root_.List.mem_of_mem_take hx))
      have hW : Model.volume (T.drop jj) = Model.volume (F.drop a) := by
        have e1 := volume_split T jj
        have e2 := volume_split F a
        rw [← hvv, e2, hlead] at e1
        exact (Nat.eq_of_mul_eq_mul_left hlpos e1).symm
      rw [hW]
      simp only [AInt.eq, decide_true]
      rfl
    · have hneg := landing_neg (Model.volume (F.take a)) p T 0 1 (by omega)
      rw [hneg]
      simp only [hm1, ↓reduceIte]
      rfl
  · simp only [hd, ↓reduceIte, hm1]
    rfl

/-- The precondition can hold: ml's reshape of `[2, 6]` to `[2, 2, 3]` along
axis 1 over 2 devices, at element 5. -/
theorem split_landing_keeps_device_law_witness_holds : Laws.split_landing_keeps_device_law_witness :=
  ⟨ints [2, 6], ints [2, 2, 3], AInt.ofInt 1, AInt.ofInt 2, AInt.ofInt 5, by rfl⟩

/-! ## Pins -/

/-- That reshape lands on axis 1 of `to`, so the law is not true only because
`split_landing` answers -1. -/
theorem lands_on_axis_1 :
    ShapeRules.split_landing (ints [2, 6]) (ints [2, 2, 3]) (AInt.ofInt 1) (AInt.ofInt 2) =
      pure (AInt.ofInt 1) := rfl

/-- `split_landing` refuses `[2, 3, 2]` to `[2, 6]` along axis 1 over 2
devices: 3 does not split in 2. -/
theorem refuses_uneven :
    ShapeRules.split_landing (ints [2, 3, 2]) (ints [2, 6]) (AInt.ofInt 1) (AInt.ofInt 2) =
      pure (AInt.ofInt (-1)) := rfl

/-- Without that check it would land on axis 1 of `[2, 6]`, and element 2 would
move from device 1 to device 0: the planted bug of `lawtest.py --self-test`. -/
theorem unchecked_moves :
    Laws.split_holder (ints [2, 3, 2]) (AInt.ofInt 1) (AInt.ofInt 2) (AInt.ofInt 2) =
        pure (AInt.ofInt 1) ∧
      Laws.split_holder (ints [2, 6]) (AInt.ofInt 1) (AInt.ofInt 2) (AInt.ofInt 2) =
        pure (AInt.ofInt 0) := ⟨rfl, rfl⟩

end Agentica.Ml.Tensor.ShapeRules.Proofs
