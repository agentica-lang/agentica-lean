## Laws of ml's shape rules, stated here because the pinned source cannot carry them:
## `vendor/ml/tensor/src/shape_rules.agc` is the external ml commit of `ml-commit`, so a law over one of its
## functions lives in this file and calls it through the import. The Ml job in `translator/main.agc` reads this
## file and names the translation of the vendor file in its `imports`, so the call is written by its full name
## (`Agentica.Ml.Tensor.ShapeRules.tiled_key_head`) and the function is not written again. The handwritten
## proofs of the laws are in `Agentica/Ml/Tensor/ShapeRules/Proofs/`.

import ShapeRules from "../vendor/ml/tensor/src/shape_rules"
import TorchShapes from "../vendor/ml/tensor/src/torch_shapes"

## The precondition of `tiled_key_head_in_range`: a value head index is not negative and there is at least one
## key head. These are the guards of `tiled_key_head`, which answers -1 where either fails.
def tiled_key_head_valid(v_index: Int, k_heads: Int) -> Bool = v_index >= 0 and k_heads >= 1

## A law with a precondition: where `tiled_key_head_valid` holds, the key head that value head `v_index` reads
## is in `0...k_heads`. Unconditionally the property is false: an invalid input gives -1.
def tiled_key_head_in_range(v_index: Int, k_heads: Int) -> Bool
  head = ShapeRules.tiled_key_head(v_index, k_heads)
  head >= 0 and head < k_heads
end

## The number of elements of a tensor of `shape`: the product of its axes. It halts where a product overflows
## an `Int`, which is how the precondition below says the volume fits.
def offset_volume(shape: List[Int]) -> Int
  volume = 1
  for s in shape
    volume = volume * s
  end

  volume
end

## The precondition of `offset_in_range`: `index` is inside the box of `shape` (one entry per axis, each entry
## from 0 to its axis excluded), the two lengths together fit in an `Int` (the counting loops halt past
## `Int.MAX`, and `offset` walks its shape by a range over its size), and the volume of `shape` fits in an
## `Int` (the product halts where it overflows). Without the bounds the offset leaves `0...volume` or the
## computation halts: shape `[2, 3]` with index `[2, 0]` has offset 6, which is not below the volume 6.
def offset_valid(shape: List[Int], index: List[Int]) -> Bool
  return false if shape.size != index.size
  valid = true
  volume = 1
  axis = 0
  for s in shape
    item = index[axis]
    valid = valid and item >= 0 and item < s
    volume = volume * s
    axis = axis + 1
  end
  for _ in index
    axis = axis + 1
  end
  valid and volume >= 1
end

## A law with a precondition: where `offset_valid` holds, the row-major offset of `index` in `shape` lies in
## `0...offset_volume(shape)`, the box of the shape (`Agentica/Model/Offset.lean`, `offset_lt`).
def offset_in_range(shape: List[Int], index: List[Int]) -> Bool
  found = ShapeRules.offset(shape, index)
  volume = offset_volume(shape)
  found >= 0 and found < volume
end

## The precondition of `volume_matches`: no dimension is negative, and the volume fits an `Int` (`offset_volume` halts
## where it does not).
def volume_valid(shape: List[Int]) -> Bool
  for d in shape
    return false if d < 0
  end

  offset_volume(shape) >= 0
end

## A law with a precondition: where `volume_valid` holds, the `volume` of the libtorch backend is `ok` with the
## volume of `offset_volume`. Its error branch, which the translation cuts off (`translator/main.agc`), is the branch
## of a negative dimension, so the proof shows it is not taken (`Agentica/Ml/Tensor/ShapeRules/Proofs/Volume.lean`).
def volume_matches(shape: List[Int]) -> Bool = TorchShapes.volume(shape).unwrap! == offset_volume(shape)

## The device that holds the element at row-major offset `i` of `shape` split along `axis` over `parts` devices: the
## `holder` of ml's `tensor/test/shape_rules_test.agc`.
def split_holder(shape: List[Int], axis: Int, parts: Int, i: Int) -> Int
  after = 1
  for k in (axis + 1)...shape.size
    after = after * shape[k]
  end

  ((i / after) % shape[axis]) / (shape[axis] / parts)
end

## The precondition of `split_landing_keeps_device`: a reshape of `from` to `to`, two shapes with no empty axis and
## the same volume, which fits in an `Int` (`offset_volume` halts where it does not), an element `i` of it, and a split
## that `split_landing` does not refuse at once (it answers -1 for no parts or an axis outside `from`, where the law
## holds as it stands). The count halts past `Int.MAX`, so the two lengths fit in an `Int`, as in the VM.
def split_landing_valid(from: List[Int], to: List[Int], axis: Int, parts: Int, i: Int) -> Bool
  _count = 0
  for d in from + to
    return false if d < 1
    _count = _count + 1
  end

  return false if parts < 1 or axis < 0 or axis >= from.size
  volume = offset_volume(from)
  volume == offset_volume(to) and i >= 0 and i < volume
end

## A law with a precondition: where `split_landing_valid` holds and ml's `split_landing` finds an axis of `to` for a
## split of `from` along `axis` over `parts` devices, element `i` lies on the same device before and after the
## reshape. Without the checks of `split_landing` that both lengths split evenly the law is false: `[2, 3, 2]` to
## `[2, 6]` along axis 1 over 2 devices moves element 2 from device 1 to device 0.
def split_landing_keeps_device(from: List[Int], to: List[Int], axis: Int, parts: Int, i: Int) -> Bool
  at = ShapeRules.split_landing(from, to, axis, parts)
  return true if at < 0
  split_holder(to, at, parts, i) == split_holder(from, axis, parts, i)
end
