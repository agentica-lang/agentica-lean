/-!
# The V head order of a qwen4exp GGUF (ml#576, ml#582)

A hand model, on natural numbers, of `v_head_order` and `v_head_inverse` of
ml's `ShapeRules` (`tensor/src/shape_rules.agc`). llama.cpp's converter stores
the `v` value heads of a linear-attention layer, `k` groups of `v / k` in HF
order, in tiled order: the tensor `[k, v / k, d]` becomes `[v / k, k, d]`.

- G1 `v_head_order_bad`, `v_head_inverse_bad`: a bad config gives `[]`;
- G2 `length_v_head_order`, `length_v_head_inverse`, `v_head_order_perm`,
  `v_head_inverse_perm`, `v_head_inverse_order`: for a good config both have
  `v` entries, are permutations of `0...v` and undo each other;
- G3 `convert_index`, `load_convert`: the order is the converter's reshape,
  and the loader's `out[h] = in[inverse[h]]` gives back the HF order.

`Agentica/Ml/Tensor/ShapeRules/Proofs/VHeads.lean` ties them to the translated
code.
-/

namespace Agentica.Model

/-- `k`, `v` is a config the loader accepts: `k ≥ 1`, `v ≥ 1`, `k` divides `v`. -/
def HeadsOk (k v : Nat) : Prop := 1 ≤ k ∧ 1 ≤ v ∧ v % k = 0

instance (k v : Nat) : Decidable (HeadsOk k v) := by unfold HeadsOk; infer_instance

/-- The HF head at GGUF head `g`. -/
def order_at (k v g : Nat) : Nat := (g % k) * (v / k) + g / k

/-- The GGUF head of HF head `h`. -/
def inverse_at (k v h : Nat) : Nat := (h % (v / k)) * k + h / (v / k)

def v_head_order (k v : Nat) : List Nat :=
  if HeadsOk k v then (List.range v).map (order_at k v) else []

def v_head_inverse (k v : Nat) : List Nat :=
  if HeadsOk k v then (List.range v).map (inverse_at k v) else []

theorem v_head_order_bad {k v : Nat} (h : ¬ HeadsOk k v) : v_head_order k v = [] := by
  simp [v_head_order, h]

theorem v_head_inverse_bad {k v : Nat} (h : ¬ HeadsOk k v) : v_head_inverse k v = [] := by
  simp [v_head_inverse, h]

/-- `(q * b + a) / b = q` and `% b = a` for `a < b`. -/
private theorem divmod (q a b : Nat) (h : a < b) : (q * b + a) / b = q ∧ (q * b + a) % b = a := by
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- A map of `0...v` that is one-to-one there has no duplicates. -/
private theorem nodup_map_range {f : Nat → Nat} {v : Nat}
    (h : ∀ a < v, ∀ b < v, f a = f b → a = b) : ((List.range v).map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b ha hb hne e
  exact hne (h a (List.mem_range.mp ha) b (List.mem_range.mp hb) e)

/-- For a good config, `v = k * (v / k)` with `v / k ≥ 1`. -/
private theorem group_facts {k v : Nat} (hk : HeadsOk k v) :
    0 < k ∧ 0 < v / k ∧ v = k * (v / k) := by
  obtain ⟨hk1, hv1, hd⟩ := hk
  have hv : v = k * (v / k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  refine ⟨by omega, Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at hv; omega, hv⟩

theorem order_lt {k v g : Nat} (hk : HeadsOk k v) (hg : g < v) : order_at k v g < v := by
  obtain ⟨hk1, hv1, hd⟩ := hk
  have hv : v = k * (v / k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  have h1 : g % k < k := Nat.mod_lt _ (by omega)
  have h2 : g / k < v / k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  unfold order_at
  have : (g % k) * (v / k) + g / k < (g % k + 1) * (v / k) := by rw [Nat.succ_mul]; omega
  have : (g % k + 1) * (v / k) ≤ k * (v / k) := Nat.mul_le_mul_right _ h1
  omega

theorem inverse_lt {k v h : Nat} (hk : HeadsOk k v) (hh : h < v) : inverse_at k v h < v := by
  obtain ⟨hk1, hv1, hd⟩ := hk
  have hv : v = (v / k) * k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)).symm
  have hG : 0 < v / k := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hv; omega
  have h1 : h % (v / k) < v / k := Nat.mod_lt _ hG
  have h2 : h / (v / k) < k := (Nat.div_lt_iff_lt_mul hG).mpr (by rw [Nat.mul_comm]; omega)
  unfold inverse_at
  have : (h % (v / k)) * k + h / (v / k) < (h % (v / k) + 1) * k := by rw [Nat.succ_mul]; omega
  have : (h % (v / k) + 1) * k ≤ (v / k) * k := Nat.mul_le_mul_right _ h1
  omega

theorem inverse_order {k v g : Nat} (hk : HeadsOk k v) (hg : g < v) :
    inverse_at k v (order_at k v g) = g := by
  obtain ⟨hk0, hG, hv⟩ := group_facts hk
  have hb : g / k < v / k := (Nat.div_lt_iff_lt_mul hk0).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨hd, hm⟩ := divmod (g % k) (g / k) (v / k) hb
  unfold inverse_at order_at
  rw [hd, hm, Nat.mul_comm (g / k)]
  exact Nat.div_add_mod g k

theorem order_inverse {k v h : Nat} (hk : HeadsOk k v) (hh : h < v) :
    order_at k v (inverse_at k v h) = h := by
  obtain ⟨hk0, hG, hv⟩ := group_facts hk
  have hb : h / (v / k) < k := (Nat.div_lt_iff_lt_mul hG).mpr (by omega)
  obtain ⟨hd, hm⟩ := divmod (h % (v / k)) (h / (v / k)) k hb
  unfold inverse_at order_at
  rw [hd, hm, Nat.mul_comm (h / (v / k))]
  exact Nat.div_add_mod h (v / k)

theorem length_v_head_order {k v : Nat} (hk : HeadsOk k v) : (v_head_order k v).length = v := by
  simp [v_head_order, hk]

theorem length_v_head_inverse {k v : Nat} (hk : HeadsOk k v) :
    (v_head_inverse k v).length = v := by
  simp [v_head_inverse, hk]

theorem getElem_v_head_order {k v g : Nat} (hk : HeadsOk k v) (hg : g < (v_head_order k v).length) :
    (v_head_order k v)[g] = order_at k v g := by
  simp [v_head_order, hk]

theorem getElem_v_head_inverse {k v h : Nat} (hk : HeadsOk k v)
    (hh : h < (v_head_inverse k v).length) : (v_head_inverse k v)[h] = inverse_at k v h := by
  simp [v_head_inverse, hk]

/-- G2: the order is a permutation of `0...v`. -/
theorem v_head_order_perm {k v : Nat} (hk : HeadsOk k v) :
    (v_head_order k v).Nodup ∧ ∀ x, x ∈ v_head_order k v ↔ x < v := by
  simp only [v_head_order, hk, ↓reduceIte]
  refine ⟨nodup_map_range fun a ha b hb e => ?_, fun x => ?_⟩
  · rw [← inverse_order hk ha, ← inverse_order hk hb, e]
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact order_lt hk hg
    · intro hx; exact ⟨_, inverse_lt hk hx, order_inverse hk hx⟩

/-- G2: so is the inverse. -/
theorem v_head_inverse_perm {k v : Nat} (hk : HeadsOk k v) :
    (v_head_inverse k v).Nodup ∧ ∀ x, x ∈ v_head_inverse k v ↔ x < v := by
  simp only [v_head_inverse, hk, ↓reduceIte]
  refine ⟨nodup_map_range fun a ha b hb e => ?_, fun x => ?_⟩
  · rw [← order_inverse hk ha, ← order_inverse hk hb, e]
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact inverse_lt hk hg
    · intro hx; exact ⟨_, order_lt hk hx, inverse_order hk hx⟩

/-- G2: the two lists undo each other: `inv[ord[g]] = g` and `ord[inv[h]] = h`. -/
theorem v_head_inverse_order {k v : Nat} (hk : HeadsOk k v) :
    (∀ g, g < v → ∃ h1 h2, (v_head_inverse k v)[(v_head_order k v)[g]'h1]'h2 = g) ∧
      ∀ h, h < v → ∃ h1 h2, (v_head_order k v)[(v_head_inverse k v)[h]'h1]'h2 = h := by
  constructor
  · intro g hg
    have h1 : g < (v_head_order k v).length := by rw [length_v_head_order hk]; exact hg
    have h2 : (v_head_order k v)[g] < (v_head_inverse k v).length := by
      rw [length_v_head_inverse hk, getElem_v_head_order hk]; exact order_lt hk hg
    refine ⟨h1, h2, ?_⟩
    rw [getElem_v_head_inverse hk, getElem_v_head_order hk, inverse_order hk hg]
  · intro h hh
    have h1 : h < (v_head_inverse k v).length := by rw [length_v_head_inverse hk]; exact hh
    have h2 : (v_head_inverse k v)[h] < (v_head_order k v).length := by
      rw [length_v_head_order hk, getElem_v_head_inverse hk]; exact inverse_lt hk hh
    refine ⟨h1, h2, ?_⟩
    rw [getElem_v_head_order hk, getElem_v_head_inverse hk, order_inverse hk hh]

/-- The converter's reshape `[k, v / k, d] → [v / k, k, d]` on heads: GGUF head
`g` holds HF head `order_at g`. -/
def convert {α : Type} (k v : Nat) (hf : Nat → α) : Nat → α := fun g => hf (order_at k v g)

/-- The loader: `out[h] = in[inverse[h]]`. -/
def load {α : Type} (k v : Nat) (gguf : Nat → α) : Nat → α := fun h => gguf (inverse_at k v h)

/-- G3: the order is the converter's reshape: HF head `a * (v / k) + b` (group
`a`, member `b`) lands at GGUF head `b * k + a`. -/
theorem convert_index {α : Type} {k v a b : Nat} (ha : a < k) (hf : Nat → α) :
    convert k v hf (b * k + a) = hf (a * (v / k) + b) := by
  obtain ⟨hd, hm⟩ := divmod b a k ha
  simp only [convert, order_at, hd, hm]

/-- G3: the loader undoes the converter. -/
theorem load_convert {α : Type} {k v h : Nat} (hk : HeadsOk k v) (hh : h < v) (hf : Nat → α) :
    load k v (convert k v hf) h = hf h := by
  simp only [load, convert, order_inverse hk hh]

example : v_head_order 2 6 = [0, 3, 1, 4, 2, 5] := by decide
example : v_head_inverse 2 6 = [0, 2, 4, 1, 3, 5] := by decide

end Agentica.Model
