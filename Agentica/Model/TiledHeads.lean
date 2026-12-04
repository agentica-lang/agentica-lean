import Agentica.Model.Broadcast
import Agentica.Model.Gqa
import Agentica.Model.VHeads

/-!
# The key head of a tiled V head (ml#583)

A hand model, on natural numbers, of `tiled_key_head` and `tiled_key_heads`
of ml's `ShapeRules` (`tensor/src/shape_rules.agc`). A qwen4exp GGUF keeps the
`v` value heads in tiled order (`Agentica/Model/VHeads.lean`), and
`Delta.repeated(x, v / k, tiled: true)` (`nn/src/delta.agc`) spreads the `k`
key heads to match: reshape `[t, k, w]` to `[t, 1, k, w]`, broadcast to
`[t, v / k, k, w]`, reshape to `[t, v, w]`.

- T1 `tiled_key_heads_bad`, `length_tiled_key_heads`, `tiled_key_heads_lt`:
  a bad config gives `[]`; a good one gives `v` entries, each a key head
  below `k`;
- T2 `tiled_read_eq`, `tiled_key_heads_read`: output head `j` of the tiled
  `repeated` view reads key head `tiled_key_head k j`, modelled as the two
  reshapes (`reshape_read`, the same row-major offset) around the broadcast
  (`source`); `grouped_read_eq`: the grouped view reads `j / times`;
- T3 `tiled_key_head_order`, `tiled_key_head_inverse`: GGUF head `g` holds
  HF head `order_at k v g`, and the tiled view gives it the key head that the
  grouped view gives that HF head, so the tiled layout pairs each value head
  with the key head of HF.

`Agentica/Ml/Tensor/ShapeRules/Proofs/TiledHeads.lean` ties them to the
translated code.
-/

namespace Agentica.Model

/-- The key head that tiled value head `j` reads. -/
def tiled_key_head (k j : Nat) : Nat := j % k

def tiled_key_heads (k v : Nat) : List Nat :=
  if HeadsOk k v then (List.range v).map (tiled_key_head k) else []

theorem tiled_key_heads_bad {k v : Nat} (h : ¬ HeadsOk k v) : tiled_key_heads k v = [] := by
  simp [tiled_key_heads, h]

theorem length_tiled_key_heads {k v : Nat} (hk : HeadsOk k v) :
    (tiled_key_heads k v).length = v := by
  simp [tiled_key_heads, hk]

theorem getElem_tiled_key_heads {k v j : Nat} (hk : HeadsOk k v)
    (hj : j < (tiled_key_heads k v).length) : (tiled_key_heads k v)[j] = tiled_key_head k j := by
  simp [tiled_key_heads, hk]

/-- T1: every entry is a key head. -/
theorem tiled_key_heads_lt {k v x : Nat} (h : x ∈ tiled_key_heads k v) : x < k := by
  unfold tiled_key_heads at h
  split at h
  · rename_i hk
    simp only [List.mem_map, List.mem_range] at h
    obtain ⟨j, _, rfl⟩ := h
    exact Nat.mod_lt _ (by have := hk.1; omega)
  · simp at h

/-- A reshape from `src` to `dst`: output `out` reads the input index with the
same row-major offset. -/
def reshape_read (src dst out : List Nat) : List Nat := unoffset src (offset dst out)

/-- The input index that output `out` of `repeated(x, times, tiled: true)`
reads, for `x` of shape `[T, heads, W]`. `repeated` returns `x` itself when
`times = 1`; `tiled_read_eq` covers it, since `j % heads = j` for `j < heads`. -/
def tiled_read (T times heads W : Nat) (out : List Nat) : List Nat :=
  reshape_read [T, heads, W] [T, 1, heads, W]
    (source [T, 1, heads, W] [T, times, heads, W]
      (reshape_read [T, times, heads, W] [T, times * heads, W] out))

/-- The same for `repeated(x, times, tiled: false)`. -/
def grouped_read (T times heads W : Nat) (out : List Nat) : List Nat :=
  reshape_read [T, heads, W] [T, heads, 1, W]
    (source [T, heads, 1, W] [T, heads, times, W]
      (reshape_read [T, heads, times, W] [T, heads * times, W] out))

private theorem offset3 (a b c x y z : Nat) : offset [a, b, c] [x, y, z] = (x * b + y) * c + z := by
  simp [offset]

private theorem offset4 (a b c d x y z u : Nat) :
    offset [a, b, c, d] [x, y, z, u] = ((x * b + y) * c + z) * d + u := by
  simp [offset]

private theorem inBox3 {a b c x y z : Nat} (hx : x < a) (hy : y < b) (hz : z < c) :
    InBox [x, y, z] [a, b, c] := .cons hx (.cons hy (.cons hz .nil))

private theorem inBox4 {a b c d x y z u : Nat} (hx : x < a) (hy : y < b) (hz : z < c) (hu : u < d) :
    InBox [x, y, z, u] [a, b, c, d] := .cons hx (.cons hy (.cons hz (.cons hu .nil)))

/-- T2: output `[t, j, w]` of the tiled view reads `[t, j % heads, w]`. -/
theorem tiled_read_eq {T times heads W t j w : Nat} (ht : t < T) (hj : j < times * heads)
    (hw : w < W) : tiled_read T times heads W [t, j, w] = [t, tiled_key_head heads j, w] := by
  have hh : 0 < heads := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at hj; omega
  have hq : j / heads < times := (Nat.div_lt_iff_lt_mul hh).mpr hj
  have hr : j % heads < heads := Nat.mod_lt _ hh
  have e1 : offset [T, times * heads, W] [t, j, w] =
      offset [T, times, heads, W] [t, j / heads, j % heads, w] := by
    rw [offset3, offset4]
    have := Nat.div_add_mod' j heads
    congr 2
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  unfold tiled_read reshape_read
  rw [e1, unoffset_offset (inBox4 ht hq hr hw)]
  have e2 : source [T, 1, heads, W] [T, times, heads, W] [t, j / heads, j % heads, w] =
      [t, 0, j % heads, w] := by
    simp only [source, broadcast_lead, List.length_cons, List.length_nil, Nat.sub_self,
      List.range_succ, List.range_zero]
    simp
    refine ⟨?_, ?_, ?_⟩ <;> intro e <;> omega
  rw [e2]
  have e3 : offset [T, 1, heads, W] [t, 0, j % heads, w] = offset [T, heads, W] [t, j % heads, w] := by
    rw [offset3, offset4]; simp
  rw [e3, unoffset_offset (inBox3 ht hr hw)]
  rfl

/-- T2: output `[t, j, w]` of the grouped view reads `[t, j / times, w]`. -/
theorem grouped_read_eq {T times heads W t j w : Nat} (ht : t < T) (hj : j < heads * times)
    (hw : w < W) : grouped_read T times heads W [t, j, w] = [t, gqa_kv_head j times, w] := by
  have hs : 0 < times := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at hj; omega
  have hq : j / times < heads := (Nat.div_lt_iff_lt_mul hs).mpr hj
  have hr : j % times < times := Nat.mod_lt _ hs
  have e1 : offset [T, heads * times, W] [t, j, w] =
      offset [T, heads, times, W] [t, j / times, j % times, w] := by
    rw [offset3, offset4]
    have := Nat.div_add_mod' j times
    congr 2
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  unfold grouped_read reshape_read
  rw [e1, unoffset_offset (inBox4 ht hq hr hw)]
  have e2 : source [T, heads, 1, W] [T, heads, times, W] [t, j / times, j % times, w] =
      [t, j / times, 0, w] := by
    simp only [source, broadcast_lead, List.length_cons, List.length_nil, Nat.sub_self,
      List.range_succ, List.range_zero]
    simp
    exact ⟨fun _ => by omega, fun e => by rw [e] at hq; exact (Nat.lt_one_iff.mp hq).symm, fun _ => by omega⟩
  rw [e2]
  have e3 : offset [T, heads, 1, W] [t, j / times, 0, w] = offset [T, heads, W] [t, j / times, w] := by
    rw [offset3, offset4]; simp
  rw [e3, unoffset_offset (inBox3 ht hq hw)]
  rfl

/-- T2: `tiled_key_heads k v` lists the key head that each output head of
`repeated(x, v / k, tiled: true)` reads, `x` of shape `[T, k, W]`. -/
theorem tiled_key_heads_read {T k v W t j w : Nat} (hk : HeadsOk k v) (ht : t < T) (hw : w < W)
    (hj : j < (tiled_key_heads k v).length) :
    tiled_read T (v / k) k W [t, j, w] = [t, (tiled_key_heads k v)[j], w] := by
  have hv : v / k * k = v := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk.2.2)
  rw [getElem_tiled_key_heads hk]
  rw [length_tiled_key_heads hk] at hj
  exact tiled_read_eq ht (by rw [hv]; exact hj) hw

/-- T3: GGUF head `g` reads, in the tiled view, the key head that the HF head
it holds reads in the grouped view. -/
theorem tiled_key_head_order {k v g : Nat} (hk : HeadsOk k v) (hg : g < v) :
    tiled_key_head k g = gqa_kv_head (order_at k v g) (v / k) := by
  have hv : v = k * (v / k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk.2.2)).symm
  have hk0 : 0 < k := by have := hk.1; omega
  have hG : 0 < v / k := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at hv; have := hk.2.1; omega
  have hb : g / k < v / k := (Nat.div_lt_iff_lt_mul hk0).mpr (by rw [Nat.mul_comm]; omega)
  unfold tiled_key_head gqa_kv_head order_at
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hG, Nat.div_eq_of_lt hb, Nat.zero_add]

/-- T3: the same from the HF side: HF head `h` sits at GGUF head
`inverse_at k v h`, whose tiled key head is `h / (v / k)`. -/
theorem tiled_key_head_inverse {k v h : Nat} (hk : HeadsOk k v) (hh : h < v) :
    tiled_key_head k (inverse_at k v h) = gqa_kv_head h (v / k) := by
  rw [tiled_key_head_order hk (inverse_lt hk hh), order_inverse hk hh]

example : tiled_key_heads 2 6 = [0, 1, 0, 1, 0, 1] := by decide

end Agentica.Model
