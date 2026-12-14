import Agentica.Ml.Tensor.ShapeRules.Laws

/-!
# The law `volume_matches`: a cutoff that is not reached

`volume` of ml's libtorch backend (`tensor/src/torch_shapes.agc`) builds the
message of its error, for a negative dimension, by interpolating the shape,
which the translator does not write. The job cuts that expression off
(`translator/main.agc`): the translation has `Agentica.cutoff` there, an
outcome no theorem about `.ok` can pass.

So the law `volume_matches` of `ml/shape_laws.agc` holds only because its
precondition `volume_valid` (no negative dimension, a volume that fits an
`Int`) keeps every call away from that branch: `volume_loop` shows the loop
never takes it when no dimension is negative, and then `volume` is `.ok` of
the volume of `offset_volume`.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Laws

open Agentica.Ml.Tensor

/-- With no negative dimension, the loop of `volume` is the loop of
`offset_volume`: the branch with the cutoff is never taken. -/
theorem volume_loop (l : _root_.List AInt) (h : ∀ d ∈ l, AInt.lt d (AInt.ofInt 0) = false) :
    ∀ acc : AInt,
      forIn l ((none : Option (Result AInt)), acc) (fun d (s : Option (Result AInt) × AInt) =>
        if AInt.lt d (AInt.ofInt 0) = true then do
          let t1 ← (Agentica.cutoff : M String)
          pure (ForInStep.done (some (Result.error { message := t1 }), s.snd))
        else do
          let x ← AInt.mul s.snd d
          pure (ForInStep.yield ((none : Option (Result AInt)), x))) =
      (do
        let v ← forIn l acc (fun d (s : AInt) => do
          let x ← AInt.mul s d
          pure (ForInStep.yield x))
        pure ((none : Option (Result AInt)), v)) := by
  induction l with
  | nil => intro acc; rfl
  | cons d ds ih =>
    intro acc
    have hd : AInt.lt d (AInt.ofInt 0) = false := h d (by simp)
    have hds : ∀ e ∈ ds, AInt.lt e (AInt.ofInt 0) = false := fun e he => h e (by simp [he])
    simp only [_root_.List.forIn_cons, hd, Bool.false_eq_true, ↓reduceIte]
    cases hm : AInt.mul acc d with
    | error e => rfl
    | ok x =>
      simp only [bind, Except.bind, pure, Except.pure]
      exact ih hds x

/-- The loop of `volume_valid` is `.ok` of no early return exactly when no
dimension is negative. -/
theorem valid_loop (l : _root_.List AInt) :
    forIn l ((none : Option Bool), ()) (fun d (_ : Option Bool × Unit) =>
        if AInt.lt d (AInt.ofInt 0) = true then pure (ForInStep.done (some false, ()))
        else pure (ForInStep.yield ((none : Option Bool), ()))) =
      (if ∀ d ∈ l, AInt.lt d (AInt.ofInt 0) = false then pure ((none : Option Bool), ())
        else (pure (some false, ()) : M (Option Bool × Unit))) := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [_root_.List.forIn_cons]
    by_cases hd : AInt.lt d (AInt.ofInt 0) = true
    · simp [hd]
    · have hf : AInt.lt d (AInt.ofInt 0) = false := by simpa only [Bool.not_eq_true] using hd
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      simp only [bind, Except.bind, pure, Except.pure] at ih ⊢
      rw [ih]
      simp [hf]

/-- The precondition gives no negative dimension and a volume that fits. -/
theorem of_volume_valid (shape : _root_.List AInt) (h : volume_valid shape = .ok true) :
    (∀ d ∈ shape, AInt.lt d (AInt.ofInt 0) = false) ∧ ∃ v, offset_volume shape = .ok v := by
  unfold volume_valid at h
  rw [valid_loop] at h
  by_cases hn : ∀ d ∈ shape, AInt.lt d (AInt.ofInt 0) = false
  · refine ⟨hn, ?_⟩
    have e : (if ∀ d ∈ shape, AInt.lt d (AInt.ofInt 0) = false then
        (pure ((none : Option Bool), ()) : M (Option Bool × Unit)) else pure (some false, ())) =
        pure (none, ()) := by
      rw [ite_eq_left_iff]
      exact fun hc => absurd hn hc
    rw [e] at h
    cases hv : offset_volume shape with
    | error e => simp [hv, bind, Except.bind, pure, Except.pure] at h
    | ok v => exact ⟨v, rfl⟩
  · simp [hn, bind, Except.bind, pure, Except.pure] at h

/-- Off the cutoff, `volume` is `.ok` of the volume of `offset_volume`. -/
theorem volume_eq (shape : _root_.List AInt) (h : ∀ d ∈ shape, AInt.lt d (AInt.ofInt 0) = false)
    (v : AInt) (hv : offset_volume shape = .ok v) : TorchShapes.volume shape = .ok (.ok v) := by
  unfold TorchShapes.volume
  unfold offset_volume at hv
  dsimp only at hv ⊢
  rw [volume_loop shape h]
  simp only [bind, Except.bind, pure, Except.pure] at hv ⊢
  split at hv <;> simp_all

/-- The law of `ml/shape_laws.agc` under its precondition, as the translator
wrote it. -/
theorem volume_matches_law_holds : volume_matches_law := by
  intro shape h
  obtain ⟨hn, v, hv⟩ := of_volume_valid shape h
  unfold volume_matches
  rw [volume_eq shape hn v hv, hv]
  simp [Agentica.Result.unwrap!, AInt.eq, bind, Except.bind, pure, Except.pure]

/-- The cutoff is the outcome on a negative dimension: no `.ok` and no VM
code, so the law would fail if its precondition let one through. -/
theorem volume_cutoff_reached : TorchShapes.volume [AInt.ofInt (-1)] = .error .cutoff := rfl

/-- The precondition can hold: the shape `[2, 3]`. -/
theorem volume_matches_law_witness_holds : volume_matches_law_witness :=
  ⟨[AInt.ofInt 2, AInt.ofInt 3], rfl⟩

end Agentica.Ml.Tensor.ShapeRules.Laws
