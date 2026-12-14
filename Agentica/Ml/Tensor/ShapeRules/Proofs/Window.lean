import Agentica.Ml.Tensor.ShapeRules.Laws
import Agentica.Ml.Tensor.ShapeRules.Proofs.Steps
import Agentica.Ml.Tensor.Window

/-!
# The window count: `windowed_length` and the guards of `tensor.agc`

ml's `windowed_length(length, kernel, stride, padding)` is
`(length + 2 * padding - kernel) / stride + 1`, the `L_out` of `conv1d`,
`avg_pool1d`, `conv2d` and the pools (`tensor/src/shapes.agc`). It counts the
windows only where the padded length holds one window: with `length = 1`,
`kernel = 2`, `stride = 2` it says 1, and no window fits. The guards that rule
that out are `check_window` and `check_window_fits` of `tensor.agc`, which are
private, so `Window.lean` translates them from the pinned source and the law
file writes their conditions as `window_valid`.

- `window_valid_iff` reads `window_valid` as a statement about the values.
- `window_valid_iff_guards` says it holds exactly where ml's two guards pass,
  the kernel is not negative and the count fits an `Int` (`windowed_length`
  adds 1, which halts at `Int.MAX`).
- `windowed_length_spec` computes the result, and `window_count` is the claim
  of the law: `(out - 1) * stride + kernel <= length + 2 * padding < out *
  stride + kernel`, on mathematical integers. The law of the VM states it as a
  slack in `0...stride`, which cannot overflow where the two sides can.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-- The values `window_valid` accepts: a stride of at least 1, a padding and a
kernel that are not negative, a length of at least 1 that holds a window, no
overflow in the padded length, and a count that fits. -/
def Valid (L K s p : AInt) : Prop :=
  1 ≤ s.bits.toInt ∧ 0 ≤ p.bits.toInt ∧ 1 ≤ L.bits.toInt ∧ 0 ≤ K.bits.toInt ∧
  2 * p.bits.toInt < 2 ^ 63 ∧ L.bits.toInt + 2 * p.bits.toInt < 2 ^ 63 ∧
  K.bits.toInt ≤ L.bits.toInt + 2 * p.bits.toInt ∧
  L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt < 9223372036854775807

theorem window_valid_iff (L K s p : AInt) :
    Laws.window_valid L K s p = .ok true ↔ Valid L K s p := by
  unfold Laws.window_valid Valid
  have hL := iv_bounds L
  have hK := iv_bounds K
  have hp := iv_bounds p
  rcases mul_cases (AInt.ofInt 2) p with ⟨c1, e1, v1', l1, u1⟩ | ⟨e1, o1⟩
  · simp only [v2] at v1' l1 u1
    simp only [AInt.lt, AInt.ge, e1, Bind.bind, Except.bind, pure, Except.pure, decide_eq_true_eq,
      v0, v1, vmax]
    rcases add_cases L c1 with ⟨c2, e2, v2', l2, u2⟩ | ⟨e2, o2⟩
    · simp only [e2]
      rcases sub_cases c2 K with ⟨c3, e3, v3, l3, u3⟩ | ⟨e3, o3⟩
      · simp only [e3]
        (repeat' split) <;> simp_all <;> omega
      · simp only [e3]
        (repeat' split) <;> simp_all <;> omega
    · simp only [e2]
      (repeat' split) <;> simp_all <;> omega
  · simp only [AInt.lt, e1, Bind.bind, Except.bind, pure, Except.pure, decide_eq_true_eq, v0, v1]
    (repeat' split) <;> simp_all <;> omega

/-- ml's `check_window` passes exactly for a stride of at least 1 and a padding that is not negative. -/
theorem check_window_iff (s p : AInt) (op : String) :
    Window.check_window s p op = .ok (.ok true) ↔ 1 ≤ s.bits.toInt ∧ 0 ≤ p.bits.toInt := by
  unfold Window.check_window
  simp only [AInt.lt, v0, v1, pure, Except.pure]
  (repeat' split) <;> simp_all <;> omega

/-- ml's `check_window_fits` passes exactly for a length of at least 1 that, padded, holds the kernel, with no
overflow in the padded length. -/
theorem check_window_fits_iff (L K p : AInt) (op : String) :
    Window.check_window_fits L K p op = .ok (.ok true) ↔
      1 ≤ L.bits.toInt ∧ 2 * p.bits.toInt < 2 ^ 63 ∧ -2 ^ 63 ≤ 2 * p.bits.toInt ∧
        L.bits.toInt + 2 * p.bits.toInt < 2 ^ 63 ∧ -2 ^ 63 ≤ L.bits.toInt + 2 * p.bits.toInt ∧
        K.bits.toInt ≤ L.bits.toInt + 2 * p.bits.toInt := by
  unfold Window.check_window_fits
  have hL := iv_bounds L
  have hp := iv_bounds p
  rcases mul_cases (AInt.ofInt 2) p with ⟨c1, e1, v1', l1, u1⟩ | ⟨e1, o1⟩
  · simp only [v2] at v1' l1 u1
    simp only [AInt.lt, e1, Bind.bind, Except.bind, pure, Except.pure, v1]
    rcases add_cases L c1 with ⟨c2, e2, v2', l2, u2⟩ | ⟨e2, o2⟩
    · simp only [e2]
      (repeat' split) <;> simp_all <;> omega
    · simp only [e2]
      (repeat' split) <;> simp_all <;> omega
  · simp only [AInt.lt, e1, Bind.bind, Except.bind, pure, Except.pure, v1]
    (repeat' split) <;> simp_all <;> omega

/-- The precondition of the window laws is where ml's two guards pass, the kernel is not negative and the count fits
an `Int` (`windowed_length` adds 1, which halts at `Int.MAX`). -/
theorem window_valid_iff_guards (L K s p : AInt) (op op' : String) :
    Laws.window_valid L K s p = .ok true ↔
      Window.check_window s p op = .ok (.ok true) ∧ Window.check_window_fits L K p op' = .ok (.ok true) ∧
        0 ≤ K.bits.toInt ∧ L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt < 9223372036854775807 := by
  rw [window_valid_iff, check_window_iff, check_window_fits_iff]
  unfold Valid
  have hL := iv_bounds L
  have hp := iv_bounds p
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.2.1, by omega, h.2.2.2.2.2.1, by omega, h.2.2.2.2.2.2.1⟩, ?_, ?_⟩ <;> omega
  · intro h
    omega

/-- Floor division leaves a slack in `0...s`: `t / s * s <= t < (t / s + 1) * s`. -/
theorem slack_bounds (t s : Int) (hs : 0 < s) : 0 ≤ t - t / s * s ∧ t - t / s * s < s := by
  have h1 := Int.ediv_mul_le t (by omega : s ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self t hs
  rw [Int.add_mul, Int.one_mul] at h2
  omega

/-- Where `Valid` holds, `windowed_length` is `(length + 2 * padding - kernel) / stride + 1`. -/
theorem windowed_length_spec (L K s p : AInt) (h : Valid L K s p) :
    ∃ out, Shapes.windowed_length L K s p = .ok out ∧
      out.bits.toInt = (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) / s.bits.toInt + 1 := by
  obtain ⟨hs, hp, hL, hK, h2p, hLp, hKL, hmax⟩ := h
  rcases mul_cases (AInt.ofInt 2) p with ⟨c1, e1, v1', l1, u1⟩ | ⟨e1, o1⟩
  · simp only [v2] at v1' l1 u1
    rcases add_cases L c1 with ⟨c2, e2, v2', l2, u2⟩ | ⟨e2, o2⟩
    · rcases sub_cases c2 K with ⟨c3, e3, v3, l3, u3⟩ | ⟨e3, o3⟩
      · obtain ⟨c4, e4, v4⟩ := div_pos c3 s hs
        have hq : 0 ≤ c3.bits.toInt / s.bits.toInt := Int.ediv_nonneg (by omega) (by omega)
        have hle : c3.bits.toInt / s.bits.toInt ≤ c3.bits.toInt := Int.ediv_le_self _ (by omega)
        have hv4 : c4.bits.toInt = c3.bits.toInt / s.bits.toInt := by
          rw [v4, Int.tdiv_eq_ediv_of_nonneg (by omega)]
        rcases add_cases c4 (AInt.ofInt 1) with ⟨c5, e5, v5, l5, u5⟩ | ⟨e5, o5⟩
        · simp only [v1] at v5
          refine ⟨c5, ?_, ?_⟩
          · unfold Shapes.windowed_length
            simp only [e1, e2, e3, e4, e5, Bind.bind, Except.bind]
          · rw [v5, hv4, v3, v2', v1']
        · simp only [v1] at o5
          omega
      · omega
    · omega
  · simp only [v2] at o1
    omega

/-- The count of the law, on mathematical integers: `out` windows of `kernel` positions, moved by `stride`, are the
ones that fit in the padded length, so the last one fits and one more would not. -/
theorem window_count (L K s p out : AInt) (h : Valid L K s p)
    (ho : out.bits.toInt = (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) / s.bits.toInt + 1) :
    (out.bits.toInt - 1) * s.bits.toInt + K.bits.toInt ≤ L.bits.toInt + 2 * p.bits.toInt ∧
      L.bits.toInt + 2 * p.bits.toInt < out.bits.toInt * s.bits.toInt + K.bits.toInt := by
  obtain ⟨hs, -, -, -, -, -, hKL, -⟩ := h
  have hb := slack_bounds (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) s.bits.toInt (by omega)
  rw [ho, Int.add_sub_cancel, Int.add_mul, Int.one_mul]
  omega

/-- The slack the law checks: the length left after the last window is in `0...stride`. -/
theorem window_counted_ok (L K s p out : AInt) (h : Valid L K s p)
    (ho : out.bits.toInt = (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) / s.bits.toInt + 1) :
    Laws.window_counted L K s p out = .ok true := by
  obtain ⟨hs, hp, hL, hK, h2p, hLp, hKL, hmax⟩ := h
  have hb := slack_bounds (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) s.bits.toInt (by omega)
  have hq : 0 ≤ (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) / s.bits.toInt :=
    Int.ediv_nonneg (by omega) (by omega)
  have hout := iv_bounds out
  generalize hqq : (L.bits.toInt + 2 * p.bits.toInt - K.bits.toInt) / s.bits.toInt = q at *
  have hqs : 0 ≤ q * s.bits.toInt := Int.mul_nonneg hq (by omega)
  rcases mul_cases (AInt.ofInt 2) p with ⟨c1, e1, v1', l1, u1⟩ | ⟨e1, o1⟩
  · simp only [v2] at v1' l1 u1
    rcases add_cases L c1 with ⟨c2, e2, v2', l2, u2⟩ | ⟨e2, o2⟩
    · rcases sub_cases c2 K with ⟨c3, e3, v3, l3, u3⟩ | ⟨e3, o3⟩
      · rcases sub_cases out (AInt.ofInt 1) with ⟨c4, e4, v4, l4, u4⟩ | ⟨e4, o4⟩
        · simp only [v1] at v4
          have hc4 : c4.bits.toInt = q := by omega
          rcases mul_cases c4 s with ⟨c5, e5, v5, l5, u5⟩ | ⟨e5, o5⟩
          · rw [hc4] at v5
            rcases sub_cases c3 c5 with ⟨c6, e6, v6, l6, u6⟩ | ⟨e6, o6⟩
            · unfold Laws.window_counted
              simp only [AInt.ge, AInt.lt, e1, e2, e3, e4, e5, e6, v0, Bind.bind, Except.bind, pure, Except.pure]
              have h0 : 0 ≤ c6.bits.toInt := by omega
              have h1 : c6.bits.toInt < s.bits.toInt := by omega
              simp [h0, h1]
            · omega
          · rw [hc4] at o5
            omega
        · simp only [v1] at o4
          omega
      · omega
    · omega
  · simp only [v2] at o1
    omega

/-- The law `windowed_length_counts` of `ml/shape_laws.agc`, as the translator wrote it. -/
theorem windowed_length_counts_law_holds : Laws.windowed_length_counts_law := by
  intro L K s p h
  rw [window_valid_iff] at h
  obtain ⟨out, e, v⟩ := windowed_length_spec L K s p h
  unfold Laws.windowed_length_counts
  simp only [e, Bind.bind, Except.bind]
  exact window_counted_ok L K s p out h v

/-- The precondition can hold: length 5, kernel 3, stride 2, padding 0. -/
theorem windowed_length_counts_law_witness_holds : Laws.windowed_length_counts_law_witness :=
  ⟨AInt.ofInt 5, AInt.ofInt 3, AInt.ofInt 2, AInt.ofInt 0, rfl⟩

end Agentica.Ml.Tensor.ShapeRules.Proofs
