## Writes the Lean translations of `JOBS` (run from the root of the repository): `agentica translator/main.agc`.
## `--check` translates again in memory and exits 1 with the list of files that differ.

import Analysis from "std/analysis"
import Lean from "lean"

JOBS = [
  Lean.Job(
    source: "std/binary",
    roots: [
      "read_u8", "read_i8", "read_u16_be", "read_u16_le", "read_i16_be", "read_i16_le", "read_u32_be", "read_u32_le",
      "read_i32_be", "read_i32_le", "read_u64_be", "read_u64_le", "read_i64_be", "read_i64_le", "read_frame_length",
      "write_u8", "write_i8", "write_u16_be", "write_u16_le", "write_i16_be", "write_i16_le", "write_u32_be",
      "write_u32_le", "write_i32_be", "write_i32_le", "write_u64_be", "write_u64_le", "write_i64_be", "write_i64_le",
      "frame",
    ],
    path: "Agentica/Std/Binary.lean",
    namespace: "Agentica.Std.Binary",
  ),
  Lean.Job(
    source: "samples/loops.agc",
    roots: [
      "sum_range", "count_even", "first_above", "walk", "prefix_sums", "index_of", "unique_reversed", "bump",
      "count_inclusive", "grow", "twice", "pairs_to", "walk_from", "sum_empty_range", "small_divisor", "ten_div_mul",
    ],
    laws: ["sum_empty_range", "ten_div_mul"],
    requires: {"ten_div_mul": "small_divisor"},
    path: "Agentica/Samples/Loops.lean",
    namespace: "Agentica.Samples.Loops",
  ),
  Lean.Job(
    source: "samples/lists.agc",
    roots: ["member", "length_of", "member_agrees"],
    laws: ["member_agrees"],
    path: "Agentica/Samples/Lists.lean",
    namespace: "Agentica.Samples.Lists",
  ),
  Lean.Job(
    source: "samples/records.agc",
    roots: ["normalize", "end_of", "capped", "capped_or", "build_order", "normalize_twice"],
    laws: ["normalize_twice"],
    path: "Agentica/Samples/Records.lean",
    namespace: "Agentica.Samples.Records",
  ),
  Lean.Job(
    source: "vendor/ml/tensor/src/shape_rules.agc",
    roots: [
      "gqa_group", "gqa_kv_head", "gqa_folded_query", "gqa_scores_shape", "gqa_full_scores", "gqa_context_shape",
      "gqa_batch_dims", "folded_index", "offset", "matmul_rhs_contract", "matmul_lhs_contract", "matmul_shape",
      "batch_matmul_batch", "batch_matmul_contract", "broadcast_dims", "broadcast_mismatch", "free_slot", "slot_width",
      "slot_of_row", "slot_write_index", "slot_write_axes", "slot_prefill_start", "slot_range", "slots_valid",
      "v_head_order", "v_head_inverse", "attn_qkv_gate_splits", "ssm_qkv_splits", "ssm_beta_alpha_splits",
      "hc_down_inject_splits", "splits_cover?", "split_landing", "tiled_key_head", "tiled_key_heads",
      "ple_table_offset", "ple_row_bytes", "ple_row_offset", "ple_bad_head", "ple_row_id", "ple_row_ids_valid?",
    ],
    path: "Agentica/Ml/Tensor/ShapeRules.lean",
    namespace: "Agentica.Ml.Tensor.ShapeRules",
  ),
  Lean.Job(
    source: "vendor/ml/tensor/src/shapes.agc",
    roots: [
      "volume", "windowed_length", "conv1d_output_shape", "avg_pool1d_output_shape", "conv2d_output_shape",
      "pool2d_output_shape",
    ],
    # The messages of a negative dimension and of an overflow interpolate the List: reached only on an error.
    cutoffs: {"volume": ["10:18", "16:18"]},
    path: "Agentica/Ml/Tensor/Shapes.lean",
    namespace: "Agentica.Ml.Tensor.Shapes",
  ),
  Lean.Job(
    source: "vendor/ml/tensor/src/tensor.agc",
    roots: ["check_window", "check_window_fits"],
    path: "Agentica/Ml/Tensor/Window.lean",
    namespace: "Agentica.Ml.Tensor.Window",
  ),
  Lean.Job(
    source: "ml/shape_laws.agc",
    roots: [
      "tiled_key_head_valid", "tiled_key_head_in_range", "offset_volume", "offset_valid", "offset_in_range",
      "volume_fits", "volume_exact", "window_valid", "window_counted", "windowed_length_counts", "window1d_valid",
      "conv1d_valid", "conv1d_shape_counts", "avg_pool1d_shape_counts", "window2d_valid", "conv2d_valid",
      "conv2d_shape_counts", "pool2d_valid", "pool2d_shape_counts", "split_holder", "split_landing_valid",
      "split_landing_keeps_device",
    ],
    laws: [
      "tiled_key_head_in_range", "offset_in_range", "volume_exact", "windowed_length_counts", "conv1d_shape_counts",
      "avg_pool1d_shape_counts", "conv2d_shape_counts", "pool2d_shape_counts", "split_landing_keeps_device",
    ],
    requires: {
      "tiled_key_head_in_range": "tiled_key_head_valid",
      "offset_in_range": "offset_valid",
      "volume_exact": "volume_fits",
      "windowed_length_counts": "window_valid",
      "conv1d_shape_counts": "conv1d_valid",
      "avg_pool1d_shape_counts": "window1d_valid",
      "conv2d_shape_counts": "conv2d_valid",
      "pool2d_shape_counts": "pool2d_valid",
      "split_landing_keeps_device": "split_landing_valid",
    },
    imports: {
      "vendor/ml/tensor/src/shape_rules.agc": "Agentica.Ml.Tensor.ShapeRules",
      "vendor/ml/tensor/src/shapes.agc": "Agentica.Ml.Tensor.Shapes",
    },
    path: "Agentica/Ml/Tensor/ShapeRules/Laws.lean",
    namespace: "Agentica.Ml.Tensor.ShapeRules.Laws",
  ),
]

def main() -> Void
  check = System.args().include?("--check")
  session = Analysis.open(Analysis.workspace())
  failed = false
  founds: List[Analysis.Bodies] = []
  for job in JOBS
    case Analysis.bodies(session, job.source)
      ok(found) -> founds = founds.push(found)
      error(e) ->
        IO.warn("translator: #{job.source}: #{e.message}")
        System.exit(1)
    end
  end
  reach = Lean.cut_reach(JOBS, founds, {})
  for job in JOBS
    case run(session, job, check, reach)
      ok(_) -> nil
      error(e) ->
        IO.warn("translator: #{job.path}: #{e.message}")
        failed = true
    end
  end
  if failed
    System.exit(1)
  end
end

private

def run(session: Analysis.Session, job: Lean.Job, check: Bool, reach: Map[String, Map[String, String]]) -> Result[Void]
  found = try Analysis.bodies(session, job.source)
  outline = try Analysis.outline(session, job.source)
  text = try Lean.translate_with(job, found, outline, reach)
  if check
    current = File.read_text(job.path).unwrap_or("")
    return error("stale: run agentica translator/main.agc") if current != text

    return ok()
  end
  File.write_text(job.path, text)
end
