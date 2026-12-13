## Laws of ml's shape rules, stated here because the pinned source cannot carry them:
## `vendor/ml/tensor/src/shape_rules.agc` is the external ml commit of `ml-commit`, so a law over one of its
## functions lives in this file and calls it through the import. The Ml job in `translator/main.agc` reads this
## file and names the translation of the vendor file in its `imports`, so the call is written by its full name
## (`Agentica.Ml.Tensor.ShapeRules.tiled_key_head`) and the function is not written again. The handwritten
## proof of the law is in `Agentica/Ml/Tensor/ShapeRules/Proofs/TiledKeyHeadRange.lean`.

import ShapeRules from "../vendor/ml/tensor/src/shape_rules"

## The precondition of `tiled_key_head_in_range`: a value head index is not negative and there is at least one
## key head. These are the guards of `tiled_key_head`, which answers -1 where either fails.
def tiled_key_head_valid(v_index: Int, k_heads: Int) -> Bool = v_index >= 0 and k_heads >= 1

## A law with a precondition: where `tiled_key_head_valid` holds, the key head that value head `v_index` reads
## is in `0...k_heads`. Unconditionally the property is false: an invalid input gives -1.
def tiled_key_head_in_range(v_index: Int, k_heads: Int) -> Bool
  head = ShapeRules.tiled_key_head(v_index, k_heads)
  head >= 0 and head < k_heads
end
