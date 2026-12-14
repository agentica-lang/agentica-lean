import Agentica.Ml.Tensor.ShapeRules.Proofs.Window

/-!
# The output shapes of `conv1d`, `avg_pool1d`, `conv2d` and the pools

ml's `conv1d_output_shape`, `avg_pool1d_output_shape`, `conv2d_output_shape`
and `pool2d_output_shape` (`tensor/src/shapes.agc`) keep the leading axes of
the input, put the channels of a convolution where they belong, and replace the
spatial axes by `windowed_length` of each. Where the window guards pass
(`window_valid`) the laws of `ml/shape_laws.agc` say that each spatial axis is
the window count (`Window.lean`).

The shapes are matched by their first items: the checks of the laws read the
rank from `List.size`, which wraps at `2^64` in the model, so a list is
`a :: b :: rest` with `rest` free and the proof does not use its length.
-/

set_option linter.unusedSimpArgs false

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

@[simp] theorem n0 : (AInt.ofInt 0).bits.toNat = 0 := by decide
@[simp] theorem n1 : (AInt.ofInt 1).bits.toNat = 1 := by decide
@[simp] theorem n2 : (AInt.ofInt 2).bits.toNat = 2 := by decide
@[simp] theorem n3 : (AInt.ofInt 3).bits.toNat = 3 := by decide
@[simp] theorem v3 : (AInt.ofInt 3).bits.toInt = 3 := by decide
@[simp] theorem v4 : (AInt.ofInt 4).bits.toInt = 4 := by decide

theorem sub22 : AInt.sub (AInt.ofInt 2) (AInt.ofInt 2) = pure (AInt.ofInt 0) := rfl
theorem sub21 : AInt.sub (AInt.ofInt 2) (AInt.ofInt 1) = pure (AInt.ofInt 1) := rfl
theorem sub32 : AInt.sub (AInt.ofInt 3) (AInt.ofInt 2) = pure (AInt.ofInt 1) := rfl
theorem sub31 : AInt.sub (AInt.ofInt 3) (AInt.ofInt 1) = pure (AInt.ofInt 2) := rfl
theorem range00 : Range.exclusive (AInt.ofInt 0) (AInt.ofInt 0) = [] := by decide
theorem range01 : Range.exclusive (AInt.ofInt 0) (AInt.ofInt 1) = [AInt.ofInt 0] := by decide
theorem range02 : Range.exclusive (AInt.ofInt 0) (AInt.ofInt 2) = [AInt.ofInt 0, AInt.ofInt 1] := by decide

theorem at0 {α : Type} (a : α) (rest : _root_.List α) :
    Agentica.List.at (a :: rest) (AInt.ofInt 0) = .ok a := by
  simp [Agentica.List.at]

theorem at1 {α : Type} (a b : α) (rest : _root_.List α) :
    Agentica.List.at (a :: b :: rest) (AInt.ofInt 1) = .ok b := by
  simp [Agentica.List.at]

theorem at2 {α : Type} (a b c : α) (rest : _root_.List α) :
    Agentica.List.at (a :: b :: c :: rest) (AInt.ofInt 2) = .ok c := by
  simp [Agentica.List.at]

theorem at3 {α : Type} (a b c d : α) (rest : _root_.List α) :
    Agentica.List.at (a :: b :: c :: d :: rest) (AInt.ofInt 3) = .ok d := by
  simp [Agentica.List.at]

/-- A size that reads as `n` means the list holds at least `n` items (the size wraps at `2^64`). -/
theorem len_of_size {α : Type} (xs : _root_.List α) (n : Int) (h0 : 0 ≤ n) (hn : n < 2 ^ 63)
    (h : (Agentica.List.size xs).bits.toInt = n) : n ≤ xs.length := by
  have e := BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 xs.length)
  simp only [Agentica.List.size] at h
  rw [e, BitVec.toNat_ofNat] at h
  split at h <;> omega

/-- The shape of a `conv1d` over a rank-2 input `[a, b]`: `[out_channels, windowed_length b]`. -/
theorem conv1d_rank2 (a b : AInt) (rest : _root_.List AInt) (oc k s p : AInt)
    (hsize : Agentica.List.size (a :: b :: rest) = AInt.ofInt 2) :
    Shapes.conv1d_output_shape (a :: b :: rest) oc k s p = (do
      let w ← Shapes.windowed_length b k s p
      pure [oc, w]) := by
  unfold Shapes.conv1d_output_shape
  simp only [hsize, sub22, sub21, range00, at1, Bind.bind, Except.bind, pure, Except.pure, _root_.List.forIn_nil]
  rfl

/-- The shape of a `conv1d` over a rank-3 input `[a, b, c]`: `[a, out_channels, windowed_length c]`. -/
theorem conv1d_rank3 (a b c : AInt) (rest : _root_.List AInt) (oc k s p : AInt)
    (hsize : Agentica.List.size (a :: b :: c :: rest) = AInt.ofInt 3) :
    Shapes.conv1d_output_shape (a :: b :: c :: rest) oc k s p = (do
      let w ← Shapes.windowed_length c k s p
      pure [a, oc, w]) := by
  unfold Shapes.conv1d_output_shape
  simp only [hsize, sub32, sub31, range01, at0, at2, Bind.bind, Except.bind, pure, Except.pure,
    _root_.List.forIn_cons, _root_.List.forIn_nil]
  rfl

/-- The shape of an `avg_pool1d` over `[a, b]`: `[a, windowed_length b]`. -/
theorem avg_pool1d_rank2 (a b : AInt) (rest : _root_.List AInt) (k s p : AInt)
    (hsize : Agentica.List.size (a :: b :: rest) = AInt.ofInt 2) :
    Shapes.avg_pool1d_output_shape (a :: b :: rest) k s p = (do
      let w ← Shapes.windowed_length b k s p
      pure [a, w]) := by
  unfold Shapes.avg_pool1d_output_shape
  simp only [hsize, sub21, range01, at0, at1, Bind.bind, Except.bind, pure, Except.pure,
    _root_.List.forIn_cons, _root_.List.forIn_nil]
  rfl

/-- The shape of an `avg_pool1d` over `[a, b, c]`: `[a, b, windowed_length c]`. -/
theorem avg_pool1d_rank3 (a b c : AInt) (rest : _root_.List AInt) (k s p : AInt)
    (hsize : Agentica.List.size (a :: b :: c :: rest) = AInt.ofInt 3) :
    Shapes.avg_pool1d_output_shape (a :: b :: c :: rest) k s p = (do
      let w ← Shapes.windowed_length c k s p
      pure [a, b, w]) := by
  unfold Shapes.avg_pool1d_output_shape
  simp only [hsize, sub31, range02, at0, at1, at2, Bind.bind, Except.bind, pure, Except.pure,
    _root_.List.forIn_cons, _root_.List.forIn_nil]
  rfl

/-- Where `window1d_valid` holds, the input is `[a, b]` or `[a, b, c]` (and maybe more items, hidden by the
wrapped size) and the last axis it reads is a valid window length. -/
theorem window1d_valid_cases (shape : _root_.List AInt) (k s p : AInt)
    (h : Laws.window1d_valid shape k s p = .ok true) :
    (∃ a b rest, shape = a :: b :: rest ∧ Agentica.List.size shape = AInt.ofInt 2 ∧ Valid b k s p) ∨
    (∃ a b c rest, shape = a :: b :: c :: rest ∧ Agentica.List.size shape = AInt.ofInt 3 ∧ Valid c k s p) := by
  unfold Laws.window1d_valid at h
  by_cases hc : 2 ≤ (Agentica.List.size shape).bits.toInt ∧ (Agentica.List.size shape).bits.toInt ≤ 3
  · have hlt : AInt.lt (Agentica.List.size shape) (AInt.ofInt 2) = false := by
      simp only [AInt.lt, v2]; simp; omega
    have hgt : AInt.gt (Agentica.List.size shape) (AInt.ofInt 3) = false := by
      simp only [AInt.gt, v3]; simp; omega
    simp only [hlt, hgt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h
    rcases (by omega : (Agentica.List.size shape).bits.toInt = 2 ∨ (Agentica.List.size shape).bits.toInt = 3) with hn | hn
    · have hsz : Agentica.List.size shape = AInt.ofInt 2 := AInt.ext_toInt (by simp [hn])
      have hlen := len_of_size shape 2 (by omega) (by omega) hn
      rcases shape with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · left
        refine ⟨a, b, rest, rfl, hsz, ?_⟩
        rw [hsz, sub21] at h
        simp only [at1, pure, Except.pure] at h
        exact (window_valid_iff _ _ _ _).mp h
    · have hsz : Agentica.List.size shape = AInt.ofInt 3 := AInt.ext_toInt (by simp [hn])
      have hlen := len_of_size shape 3 (by omega) (by omega) hn
      rcases shape with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · right
        refine ⟨a, b, c, rest, rfl, hsz, ?_⟩
        rw [hsz, sub31] at h
        have hat : Agentica.List.at (a :: b :: c :: rest) (AInt.ofInt 2) = .ok c := at2 a b c rest
        simp only [hat, pure, Except.pure] at h
        exact (window_valid_iff _ _ _ _).mp h
  · exfalso
    have hcond : (if AInt.lt (Agentica.List.size shape) (AInt.ofInt 2) = true then true
        else AInt.gt (Agentica.List.size shape) (AInt.ofInt 3)) = true := by
      simp only [AInt.lt, AInt.gt, v2, v3]
      (repeat' split) <;> simp_all <;> omega
    simp only [hcond, ↓reduceIte] at h
    cases h

/-- Where `window2d_valid` holds, the input starts `[a, b, h, w]` and both spatial axes are valid window lengths. -/
theorem window2d_valid_cases (shape : _root_.List AInt) (kh kw s p : AInt)
    (h : Laws.window2d_valid shape kh kw s p = .ok true) :
    ∃ a b x y rest, shape = a :: b :: x :: y :: rest ∧ Valid x kh s p ∧ Valid y kw s p := by
  unfold Laws.window2d_valid at h
  by_cases hn : AInt.ne (Agentica.List.size shape) (AInt.ofInt 4) = true
  · simp only [hn, ↓reduceIte] at h
    cases h
  · have hn' := Bool.eq_false_iff.mpr hn
    simp only [hn', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h
    have hsz : (Agentica.List.size shape).bits.toInt = 4 := by
      by_cases hs4 : (Agentica.List.size shape).bits.toInt = 4
      · exact hs4
      · exact absurd ((AInt.ne_iff _ _).mpr (by simpa using hs4)) hn
    have hlen := len_of_size shape 4 (by omega) (by omega) hsz
    rcases shape with _ | ⟨a, _ | ⟨b, _ | ⟨x, _ | ⟨y, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hx := at2 a b x (y :: rest)
      have hy := at3 a b x y rest
      simp only [hx, hy, pure, Except.pure] at h
      cases hv : Laws.window_valid x kh s p with
      | error e => simp [hv] at h
      | ok t =>
        cases t with
        | false => simp [hv] at h
        | true =>
          simp only [hv, ↓reduceIte] at h
          exact ⟨a, b, x, y, rest, rfl, (window_valid_iff _ _ _ _).mp hv, (window_valid_iff _ _ _ _).mp (by cases hw : Laws.window_valid y kw s p <;> simp_all)⟩

theorem size4 (a b c d : AInt) : Agentica.List.size [a, b, c, d] = AInt.ofInt 4 := rfl

theorem ne_self (a : AInt) : AInt.ne a a = false := by simp [AInt.ne]

/-- The shape of a `conv2d` over `[a, b, x, y]`: `[a, out_channels, H_out, W_out]`. -/
theorem conv2d_output_shape_eq (a b x y : AInt) (rest : _root_.List AInt) (oc kh kw s p ox oy : AInt)
    (ex : Shapes.windowed_length x kh s p = .ok ox) (ey : Shapes.windowed_length y kw s p = .ok oy) :
    Shapes.conv2d_output_shape (a :: b :: x :: y :: rest) oc kh kw s p = .ok [a, oc, ox, oy] := by
  unfold Shapes.conv2d_output_shape
  simp only [at0, at2 a b x (y :: rest), at3 a b x y rest, ex, ey, Bind.bind, Except.bind, pure, Except.pure]

/-- The law `conv2d_shape_counts` of `ml/shape_laws.agc`, as the translator wrote it. -/
theorem conv2d_shape_counts_law_holds : Laws.conv2d_shape_counts_law := by
  intro shape oc kh kw s p h
  obtain ⟨a, b, x, y, rest, rfl, vx, vy⟩ := window2d_valid_cases _ _ _ _ _ h
  obtain ⟨ox, ex, cx⟩ := windowed_length_spec x kh s p vx
  obtain ⟨oy, ey, cy⟩ := windowed_length_spec y kw s p vy
  have wx := window_counted_ok x kh s p ox vx cx
  have wy := window_counted_ok y kw s p oy vy cy
  unfold Laws.conv2d_shape_counts
  rw [conv2d_output_shape_eq a b x y rest oc kh kw s p ox oy ex ey]
  have hx := at2 a b x (y :: rest)
  have hy := at3 a b x y rest
  have o0 := at0 a [oc, ox, oy]
  have o1 := at1 a oc [ox, oy]
  have o2 := at2 a oc ox [oy]
  have o3 := at3 a oc ox oy ([] : _root_.List AInt)
  have s0 := at0 a (b :: x :: y :: rest)
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hx, hy, o0, o1, o2, o3, s0]
  simp only [size4, ne_self, wx, wy]
  simp

/-- The shape of a `max_pool2d` or `avg_pool2d` over `[a, b, x, y]`: `[a, b, H_out, W_out]`. -/
theorem pool2d_output_shape_eq (a b x y : AInt) (rest : _root_.List AInt) (k s p ox oy : AInt)
    (ex : Shapes.windowed_length x k s p = .ok ox) (ey : Shapes.windowed_length y k s p = .ok oy) :
    Shapes.pool2d_output_shape (a :: b :: x :: y :: rest) k s p = .ok [a, b, ox, oy] := by
  unfold Shapes.pool2d_output_shape
  simp only [at0, at1, at2 a b x (y :: rest), at3 a b x y rest, ex, ey, Bind.bind, Except.bind, pure, Except.pure]

/-- The law `pool2d_shape_counts` of `ml/shape_laws.agc`, as the translator wrote it. -/
theorem pool2d_shape_counts_law_holds : Laws.pool2d_shape_counts_law := by
  intro shape k s p h
  obtain ⟨a, b, x, y, rest, rfl, vx, vy⟩ := window2d_valid_cases _ _ _ _ _ h
  obtain ⟨ox, ex, cx⟩ := windowed_length_spec x k s p vx
  obtain ⟨oy, ey, cy⟩ := windowed_length_spec y k s p vy
  have wx := window_counted_ok x k s p ox vx cx
  have wy := window_counted_ok y k s p oy vy cy
  unfold Laws.pool2d_shape_counts
  rw [pool2d_output_shape_eq a b x y rest k s p ox oy ex ey]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [at0 a (b :: x :: y :: rest), at1 a b (x :: y :: rest), at2 a b x (y :: rest), at3 a b x y rest,
    at0 a [b, ox, oy], at1 a b [ox, oy], at2 a b ox [oy], at3 a b ox oy ([] : _root_.List AInt)]
  simp only [size4, ne_self, wx, wy]
  simp

theorem size2 (a b : AInt) : Agentica.List.size [a, b] = AInt.ofInt 2 := rfl

theorem size3 (a b c : AInt) : Agentica.List.size [a, b, c] = AInt.ofInt 3 := rfl

theorem sub11 : AInt.sub (AInt.ofInt 1) (AInt.ofInt 1) = pure (AInt.ofInt 0) := rfl

/-- The law `avg_pool1d_shape_counts` of `ml/shape_laws.agc`, as the translator wrote it. -/
theorem avg_pool1d_shape_counts_law_holds : Laws.avg_pool1d_shape_counts_law := by
  intro shape k s p h
  rcases window1d_valid_cases _ _ _ _ h with ⟨a, b, rest, rfl, hsz, vb⟩ | ⟨a, b, c, rest, rfl, hsz, vc⟩
  · obtain ⟨ob, eb, cb⟩ := windowed_length_spec b k s p vb
    have wb := window_counted_ok b k s p ob vb cb
    unfold Laws.avg_pool1d_shape_counts
    rw [avg_pool1d_rank2 a b rest k s p hsz]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [eb]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hsz, sub21, size2]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [at1 a b rest, at1 a ob ([] : _root_.List AInt)]
    simp only [ne_self, wb]
    rw [at0 a [ob], at0 a (b :: rest)]
    simp
  · obtain ⟨oc, ec, cc⟩ := windowed_length_spec c k s p vc
    have wc := window_counted_ok c k s p oc vc cc
    unfold Laws.avg_pool1d_shape_counts
    rw [avg_pool1d_rank3 a b c rest k s p hsz]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [ec]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hsz, sub31, size3]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [at2 a b c rest, at2 a b oc ([] : _root_.List AInt)]
    simp only [ne_self, wc]
    rw [at0 a [b, oc], at0 a (b :: c :: rest), at1 a b [oc], at1 a b (c :: rest)]
    simp

/-- The law `conv1d_shape_counts` of `ml/shape_laws.agc`, as the translator wrote it. -/
theorem conv1d_shape_counts_law_holds : Laws.conv1d_shape_counts_law := by
  intro shape oc k s p h
  rcases window1d_valid_cases _ _ _ _ h with ⟨a, b, rest, rfl, hsz, vb⟩ | ⟨a, b, c, rest, rfl, hsz, vc⟩
  · obtain ⟨ob, eb, cb⟩ := windowed_length_spec b k s p vb
    have wb := window_counted_ok b k s p ob vb cb
    unfold Laws.conv1d_shape_counts
    rw [conv1d_rank2 a b rest oc k s p hsz]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [eb]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hsz, sub21, size2]
    simp only [ne_self, Bool.false_eq_true, ↓reduceIte, sub11, Bind.bind, Except.bind, pure, Except.pure]
    rw [at0 oc [ob], at1 a b rest, at1 oc ob ([] : _root_.List AInt)]
    simp only [ne_self, wb]
    simp
  · obtain ⟨ow, ec, cc⟩ := windowed_length_spec c k s p vc
    have wc := window_counted_ok c k s p ow vc cc
    unfold Laws.conv1d_shape_counts
    rw [conv1d_rank3 a b c rest oc k s p hsz]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [ec]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hsz, sub31, size3]
    simp only [ne_self, Bool.false_eq_true, ↓reduceIte, sub21, Bind.bind, Except.bind, pure, Except.pure]
    rw [at1 a oc [ow], at2 a b c rest, at2 a oc ow ([] : _root_.List AInt)]
    simp only [ne_self, wc]
    rw [at0 a [oc, ow], at0 a (b :: c :: rest)]
    simp

/-- The preconditions can hold: a `[2, 8]` input with a kernel of 3, and a `[1, 1, 8, 8]` one. -/
theorem conv1d_shape_counts_law_witness_holds : Laws.conv1d_shape_counts_law_witness :=
  ⟨[AInt.ofInt 2, AInt.ofInt 8], AInt.ofInt 1, AInt.ofInt 3, AInt.ofInt 1, AInt.ofInt 0, rfl⟩

theorem avg_pool1d_shape_counts_law_witness_holds : Laws.avg_pool1d_shape_counts_law_witness :=
  ⟨[AInt.ofInt 2, AInt.ofInt 8], AInt.ofInt 3, AInt.ofInt 1, AInt.ofInt 0, rfl⟩

theorem conv2d_shape_counts_law_witness_holds : Laws.conv2d_shape_counts_law_witness :=
  ⟨[AInt.ofInt 1, AInt.ofInt 1, AInt.ofInt 8, AInt.ofInt 8], AInt.ofInt 4, AInt.ofInt 3, AInt.ofInt 3,
    AInt.ofInt 1, AInt.ofInt 0, rfl⟩

theorem pool2d_shape_counts_law_witness_holds : Laws.pool2d_shape_counts_law_witness :=
  ⟨[AInt.ofInt 1, AInt.ofInt 1, AInt.ofInt 8, AInt.ofInt 8], AInt.ofInt 2, AInt.ofInt 2, AInt.ofInt 0, rfl⟩

end Agentica.Ml.Tensor.ShapeRules.Proofs
