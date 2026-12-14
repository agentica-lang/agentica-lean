## Laws of ml's shape rules, stated here because the pinned source cannot carry them:
## `vendor/ml/tensor/src/shape_rules.agc` is the external ml commit of `ml-commit`, so a law over one of its
## functions lives in this file and calls it through the import. The Ml job in `translator/main.agc` reads this
## file and names the translation of the vendor file in its `imports`, so the call is written by its full name
## (`Agentica.Ml.Tensor.ShapeRules.tiled_key_head`) and the function is not written again. The handwritten
## proofs of the laws are in `Agentica/Ml/Tensor/ShapeRules/Proofs/`.

import ShapeRules from "../vendor/ml/tensor/src/shape_rules"
import Shapes from "../vendor/ml/tensor/src/shapes"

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

## The precondition of `volume_exact`: no dimension is negative, and the product of the dimensions fits an `Int`
## (a zero dimension makes it 0). It divides `Int.MAX` by each dimension instead of multiplying, so it never
## overflows and is not a copy of the check in `volume`: `Int.MAX / a / b` is `Int.MAX / (a * b)`.
def volume_fits(shape: List[Int]) -> Bool
  budget = 9223372036854775807
  zero = false
  for d in shape
    return false if d < 0
    if d == 0
      zero = true
    else
      budget = budget / d
    end
  end

  zero or budget >= 1
end

## A law with a precondition: where `volume_fits` holds, `volume` of ml's `shapes.agc` is `ok` of the product of the
## dimensions, and it does not halt. A zero dimension gives 0 even when the other dimensions overflow, where
## `offset_volume` halts. Past the precondition `volume` is an `error`, whose messages the translation cuts off
## (`translator/main.agc`), so the law holds only there; `Agentica/Ml/Tensor/ShapeRules/Proofs/Volume.lean` proves
## the cutoff is the outcome elsewhere and that `volume` never halts.
def volume_exact(shape: List[Int]) -> Bool
  found = Shapes.volume(shape).unwrap!
  return found == 0 if shape.include?(0)
  found == offset_volume(shape)
end

## The precondition of the window laws: the guards of ml's `tensor.agc` (`check_window`: a stride of at least 1 and a
## padding that is not negative; `check_window_fits`: a nonempty input that holds one window), a kernel that is not
## negative (it is a dimension), and a length for which `windowed_length` does not count past `Int.MAX`. Those
## functions are private to `tensor.agc`, so they are written here as `Bool`. This is a stricter copy of the two
## guards, not an exact one: it adds the kernel and the length conditions. `Agentica/Ml/Tensor/Window.lean` translates
## the guards, and `window_valid_iff_guards` proves they pass exactly where this holds with those two conditions added.
## `length + 2 * padding` halts, as in `check_window_fits`, where the padding is past `Int.MAX / 2`.
def window_valid(length: Int, kernel: Int, stride: Int, padding: Int) -> Bool
  return false if stride < 1 or padding < 0 or length < 1
  return false if length + 2 * padding < kernel
  kernel >= 0 and length + 2 * padding - kernel < 9223372036854775807
end

## `out` is the number of windows of `kernel` positions that fit in `length` padded by `padding` on each side and
## moved by `stride`: `(out - 1) * stride + kernel <= length + 2 * padding < out * stride + kernel`, as the
## slack past the last window being in `0...stride`, which does not overflow where the two sides can.
def window_counted(length: Int, kernel: Int, stride: Int, padding: Int, out: Int) -> Bool
  slack = length + 2 * padding - kernel - (out - 1) * stride
  slack >= 0 and slack < stride
end

## A law with a precondition: where `window_valid` holds, `windowed_length` is the window count. Without the check
## that the padded length holds a window the law is false: length 1, kernel 2, stride 2 gives one window.
def windowed_length_counts(length: Int, kernel: Int, stride: Int, padding: Int) -> Bool
  window_counted(length, kernel, stride, padding, Shapes.windowed_length(length, kernel, stride, padding))
end

## The precondition of `avg_pool1d_shape_counts`: a rank-2 or rank-3 input, whose last axis
## is a valid window length.
def window1d_valid(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> Bool
  return false if shape.size < 2 or shape.size > 3
  window_valid(shape[shape.size - 1], kernel, stride, padding)
end

## The precondition of `conv1d_shape_counts`: `window1d_valid`, whatever `out_channels` is.
def conv1d_valid(shape: List[Int], _out_channels: Int, kernel: Int, stride: Int, padding: Int) -> Bool
  window1d_valid(shape, kernel, stride, padding)
end

## A law with a precondition: where `conv1d_valid` holds, the shape of a `conv1d` keeps the rank and the leading axis
## (the batch of a rank-3 input), has `out_channels` before the last axis and the window count of the last one.
def conv1d_shape_counts(shape: List[Int], out_channels: Int, kernel: Int, stride: Int, padding: Int) -> Bool
  out = Shapes.conv1d_output_shape(shape, out_channels, kernel, stride, padding)
  last = shape.size - 1
  return false if out.size != shape.size or out[last - 1] != out_channels
  return false if shape.size == 3 and out[0] != shape[0]
  window_counted(shape[last], kernel, stride, padding, out[last])
end

## A law with a precondition: where `window1d_valid` holds, the shape of an `avg_pool1d` keeps the rank and the
## leading axes and has the window count of the last axis.
def avg_pool1d_shape_counts(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> Bool
  out = Shapes.avg_pool1d_output_shape(shape, kernel, stride, padding)
  last = shape.size - 1
  return false if out.size != shape.size or out[0] != shape[0]
  return false if shape.size == 3 and out[1] != shape[1]
  window_counted(shape[last], kernel, stride, padding, out[last])
end

## The precondition of the 2d window laws: a rank-4 input whose two last axes are valid
## window lengths.
def window2d_valid(shape: List[Int], kh: Int, kw: Int, stride: Int, padding: Int) -> Bool
  return false if shape.size != 4
  window_valid(shape[2], kh, stride, padding) and window_valid(shape[3], kw, stride, padding)
end

## The precondition of `conv2d_shape_counts`: `window2d_valid`, whatever `out_channels` is.
def conv2d_valid(shape: List[Int], _out_channels: Int, kh: Int, kw: Int, stride: Int, padding: Int) -> Bool
  window2d_valid(shape, kh, kw, stride, padding)
end

## A law with a precondition: where `conv2d_valid` holds, the shape of a `conv2d` is `[N, out_channels, H_out, W_out]`
## with the window counts of the two last axes.
def conv2d_shape_counts(shape: List[Int], out_channels: Int, kh: Int, kw: Int, stride: Int, padding: Int) -> Bool
  out = Shapes.conv2d_output_shape(shape, out_channels, kh, kw, stride, padding)
  return false if out.size != 4 or out[0] != shape[0] or out[1] != out_channels
  window_counted(shape[2], kh, stride, padding, out[2]) and window_counted(shape[3], kw, stride, padding, out[3])
end

## The precondition of `pool2d_shape_counts`: `window2d_valid` with the kernel on both axes.
def pool2d_valid(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> Bool
  window2d_valid(shape, kernel, kernel, stride, padding)
end

## A law with a precondition: where `pool2d_valid` holds, the shape of a `max_pool2d`
## or `avg_pool2d` is `[N, C, H_out, W_out]` with the window counts of the two last axes.
def pool2d_shape_counts(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> Bool
  out = Shapes.pool2d_output_shape(shape, kernel, stride, padding)
  return false if out.size != 4 or out[0] != shape[0] or out[1] != shape[1]
  (
    window_counted(shape[2], kernel, stride, padding, out[2]) and
    window_counted(shape[3], kernel, stride, padding, out[3])
  )
end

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
