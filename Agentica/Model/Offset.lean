/-!
# The row-major offset of an index

The hand model of ml's `ShapeRules.offset(shape, index)`
(`tensor/src/shape_rules.agc`) on natural numbers: the loop
`at = at * shape[i] + index[i]` from `at = 0`. Inside the box of a shape (each
index below its axis), the offset is a bijection onto `0...volume(shape)`:
`offset_lt`, `offset_inj` and `offset_unoffset` with `unoffset_inBox`.
`Agentica/Ml/Tensor/ShapeRules/Proofs/Offset.lean` ties it to the translated code.
-/

namespace Agentica.Model

/-- The offset of `index` in `shape`, as the loop of `ShapeRules.offset`
computes it. -/
def offset (shape index : List Nat) : Nat :=
  (shape.zip index).foldl (fun acc p => acc * p.1 + p.2) 0

/-- The number of elements of a tensor of `shape`. -/
def volume (shape : List Nat) : Nat := shape.prod

/-- `index` is inside the box of `shape`: one entry per axis, each below it. -/
inductive InBox : List Nat → List Nat → Prop
  | nil : InBox [] []
  | cons {i s : Nat} {is rest : List Nat} : i < s → InBox is rest → InBox (i :: is) (s :: rest)

/-- The index of offset `n` in `shape`: the digits of `n` in the mixed radix of
the shape. -/
def unoffset : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: rest, n => n / volume rest :: unoffset rest (n % volume rest)

private theorem foldl_start (shape index : List Nat) (a : Nat) (h : shape.length ≤ index.length) :
    (shape.zip index).foldl (fun acc p => acc * p.1 + p.2) a =
      a * volume shape + (shape.zip index).foldl (fun acc p => acc * p.1 + p.2) 0 := by
  induction shape generalizing a index with
  | nil => simp [volume]
  | cons s rest ih =>
    cases index with
    | nil => simp at h
    | cons i is =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      have h' : rest.length ≤ is.length := by simp at h; omega
      rw [ih is _ h', ih is (0 * s + i) h']
      simp only [volume, List.prod_cons, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc,
        Nat.add_assoc]

/-- The first index counts whole blocks of the rest of the shape. -/
theorem offset_cons (s i : Nat) (rest is : List Nat) (h : rest.length ≤ is.length) :
    offset (s :: rest) (i :: is) = i * volume rest + offset rest is := by
  simp only [offset, List.zip_cons_cons, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact foldl_start rest is i h

theorem InBox.length {index shape : List Nat} (h : InBox index shape) :
    index.length = shape.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Inside the box, the offset is below the volume. -/
theorem offset_lt {index shape : List Nat} (h : InBox index shape) :
    offset shape index < volume shape := by
  induction h with
  | nil => simp [offset, volume]
  | @cons i s is rest hi hrest ih =>
    rw [offset_cons s i rest is (Nat.le_of_eq hrest.length.symm)]
    simp only [volume, List.prod_cons] at ih ⊢
    have : (i + 1) * rest.prod ≤ s * rest.prod := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Two indices inside the box with one offset are the same index. -/
theorem offset_inj {a b shape : List Nat} (ha : InBox a shape) (hb : InBox b shape)
    (h : offset shape a = offset shape b) : a = b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | @cons i s is rest hi hrest ih =>
    cases hb with
    | @cons j _ js _ hj hjs =>
      rw [offset_cons s i rest is (Nat.le_of_eq hrest.length.symm),
        offset_cons s j rest js (Nat.le_of_eq hjs.length.symm)] at h
      have li := offset_lt hrest
      have lj := offset_lt hjs
      have hv : 0 < volume rest := by omega
      have e1 : i = j := by
        have := congrArg (· / volume rest) h
        rwa [Nat.mul_comm i, Nat.mul_comm j, Nat.mul_add_div hv, Nat.mul_add_div hv,
          Nat.div_eq_of_lt li, Nat.div_eq_of_lt lj] at this
      subst e1
      rw [ih hjs (by omega)]

/-- The index of an offset below the volume is inside the box. -/
theorem unoffset_inBox (shape : List Nat) (n : Nat) (h : n < volume shape) :
    InBox (unoffset shape n) shape := by
  induction shape generalizing n with
  | nil => exact InBox.nil
  | cons s rest ih =>
    simp only [volume, List.prod_cons] at h
    have hv : 0 < rest.prod := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h; omega
    refine InBox.cons ?_ (ih _ (Nat.mod_lt _ hv))
    exact (Nat.div_lt_iff_lt_mul hv).mpr h

theorem length_unoffset (shape : List Nat) (n : Nat) :
    (unoffset shape n).length = shape.length := by
  induction shape generalizing n with
  | nil => rfl
  | cons s rest ih => simp [unoffset, ih]

/-- `unoffset` undoes `offset`: every offset below the volume is reached. -/
theorem offset_unoffset (shape : List Nat) (n : Nat) (h : n < volume shape) :
    offset shape (unoffset shape n) = n := by
  induction shape generalizing n with
  | nil => simp [volume] at h; simp [offset]; omega
  | cons s rest ih =>
    simp only [volume, List.prod_cons] at h
    have hv : 0 < rest.prod := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h; omega
    rw [unoffset, offset_cons s _ rest _ (Nat.le_of_eq (length_unoffset _ _).symm),
      ih _ (Nat.mod_lt _ hv)]
    exact Nat.div_add_mod' n _

/-- `offset` undoes `unoffset` inside the box. -/
theorem unoffset_offset {index shape : List Nat} (h : InBox index shape) :
    unoffset shape (offset shape index) = index :=
  offset_inj (unoffset_inBox shape _ (offset_lt h)) h
    (offset_unoffset shape _ (offset_lt h))

theorem InBox.pos {index shape : List Nat} (h : InBox index shape) : ∀ s ∈ shape, 0 < s := by
  induction h with
  | nil => simp
  | cons hi _ ih =>
    intro s hs
    cases hs with
    | head => omega
    | tail _ hs => exact ih s hs

theorem InBox.take {index shape : List Nat} (h : InBox index shape) (k : Nat) :
    InBox (index.take k) (shape.take k) := by
  induction h generalizing k with
  | nil => simpa using InBox.nil
  | cons hi _ ih =>
    cases k with
    | zero => exact InBox.nil
    | succ k => exact InBox.cons hi (ih k)

/-- A shape with no empty axis has no prefix bigger than itself. -/
theorem volume_take_le (shape : List Nat) (hpos : ∀ s ∈ shape, 0 < s) (k : Nat) :
    volume (shape.take k) ≤ volume shape := by
  induction shape generalizing k with
  | nil => simp [volume]
  | cons s rest ih =>
    have hs := hpos s (by simp)
    have ih' := ih (fun x hx => hpos x (by simp [hx]))
    cases k with
    | zero =>
      have : 0 < volume rest := by
        have := ih' 0
        simp only [List.take_zero, volume, List.prod_nil] at this
        simp only [volume]; omega
      simp only [List.take_zero, volume, List.prod_nil, List.prod_cons] at this ⊢
      exact Nat.le_trans this (Nat.le_mul_of_pos_left _ hs)
    | succ k =>
      simp only [List.take_succ_cons, volume, List.prod_cons]
      exact Nat.mul_le_mul_left _ (ih' k)

/-- One more axis of the prefix: the loop's step. -/
theorem offset_take_succ (shape index : List Nat) (k : Nat) (hk : k < shape.length)
    (hi : k < index.length) :
    offset (shape.take (k + 1)) (index.take (k + 1)) =
      offset (shape.take k) (index.take k) * shape[k] + index[k] := by
  simp only [offset, List.take_add_one, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi,
    Option.toList_some]
  rw [List.zip_append (by simp; omega), List.foldl_append]
  rfl

theorem InBox.getElem {index shape : List Nat} (h : InBox index shape) (k : Nat)
    (hk : k < shape.length) (hi : k < index.length) : index[k] < shape[k] := by
  induction h generalizing k with
  | nil => simp at hk
  | cons hs _ ih =>
    cases k with
    | zero => simpa using hs
    | succ k => simpa using ih k (by simp at hk; omega) (by simp at hi; omega)

/-- An axis of a shape with no empty axis is at most its volume. -/
theorem le_volume (shape : List Nat) (hpos : ∀ s ∈ shape, 0 < s) (k : Nat)
    (hk : k < shape.length) :
    shape[k] ≤ volume shape := by
  induction shape generalizing k with
  | nil => simp at hk
  | cons s rest ih =>
    have hr : 0 < volume rest := by
      have := volume_take_le rest (fun x hx => hpos x (by simp [hx])) 0
      simp only [List.take_zero, volume, List.prod_nil] at this
      simp only [volume]; omega
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, volume, List.prod_cons]
      exact Nat.le_mul_of_pos_right _ hr
    | succ k =>
      simp only [List.getElem_cons_succ, volume, List.prod_cons]
      exact Nat.le_trans (ih (fun x hx => hpos x (by simp [hx])) k (by simp at hk; omega))
        (Nat.le_mul_of_pos_left _ (hpos s (by simp)))

example : offset [2, 3, 4] [1, 2, 3] = 23 := rfl

example : unoffset [2, 3, 4] 23 = [1, 2, 3] := rfl

end Agentica.Model
