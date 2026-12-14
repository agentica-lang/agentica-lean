# Runs the cases of `lake exe diffcases` on agentica (see Diff/Main.lean).
#
# Usage: agentica diff/run.agc CASES.tsv START
#
# Prints `id<TAB>result` for each case from id START on, in the format of the
# expected results. A case that halts ends the program with its diagnostic;
# scripts/difftest.py records the code and starts again after it.
#
# The harness reads and checks every argument before it calls a builtin, and
# never halts itself: a bad case prints `harness ...`. Each builtin call is in
# its own `call_` function, so a halt is a result only when its stack reaches
# one of them (scripts/difftest.py checks).
import Binary from "std/binary"
import Lists from "../samples/lists"
import Loops from "../samples/loops"
import Records from "../samples/records"
import Reference from "../vendor/ml/tensor/src/reference"
import ShapeRules from "../vendor/ml/tensor/src/shape_rules"
import ShapeLaws from "../ml/shape_laws"
import Shapes from "../vendor/ml/tensor/src/shapes"
import Types from "../vendor/ml/tensor/src/types"

# The argument kinds of each function of ml's ShapeRules: `l` a list of Ints, `i` an Int, `b` a Bool.
SHAPE_ARGS = {
  "gqa_group": "ii", "gqa_kv_head": "ii", "gqa_folded_query": "li", "gqa_scores_shape": "lii", "gqa_full_scores": "li",
  "gqa_context_shape": "lii", "gqa_batch_dims": "", "folded_index": "iiii", "offset": "ll", "offset_volume": "l",
  "volume": "l", "volume_fits": "l", "volume_exact": "l", "offset_valid": "ll", "offset_in_range": "ll",
  "windowed_length": "iiii", "window_valid": "iiii", "windowed_length_counts": "iiii", "window_valid_unguarded": "iiii", "volume_nonneg": "l",
  "conv1d_output_shape": "liiii", "avg_pool1d_output_shape": "liii", "conv2d_output_shape": "liiiii",
  "pool2d_output_shape": "liii", "window1d_valid": "liii", "conv1d_valid": "liiii", "conv1d_shape_counts": "liiii",
  "avg_pool1d_shape_counts": "liii", "window2d_valid": "liiii", "conv2d_valid": "liiiii",
  "conv2d_shape_counts": "liiiii", "pool2d_valid": "liii", "pool2d_shape_counts": "liii",
  "matmul_rhs_contract": "b", "matmul_lhs_contract": "", "matmul_shape": "lli", "batch_matmul_batch": "i",
  "batch_matmul_contract": "i", "broadcast_dims": "ii", "broadcast_mismatch": "ll", "free_slot": "li",
  "slot_width": "ii", "slot_of_row": "i", "slot_write_index": "ii", "slot_write_axes": "", "slot_prefill_start": "i",
  "slot_range": "li", "slots_valid": "li", "dot": "lllli", "v_head_order": "ii", "v_head_inverse": "ii",
  "attn_qkv_gate_splits": "liiiii", "ssm_qkv_splits": "liiii", "ssm_beta_alpha_splits": "lii",
  "hc_down_inject_splits": "liii", "splits_cover?": "li", "tiled_key_head": "ii", "tiled_key_heads": "ii",
  "tiled_key_head_valid": "ii", "tiled_key_head_in_range": "ii", "ple_table_offset": "ii", "ple_row_bytes": "iii",
  "ple_row_offset": "iii", "ple_bad_head": "lli", "ple_row_id": "iii", "ple_row_ids_valid?": "li",
  "split_landing": "llii", "split_holder": "liii", "split_landing_valid": "lliii",
  "split_landing_keeps_device": "lliii", "split_landing_unchecked": "lliii", "split_landing_unchecked_to": "lliii",
}

def call_add(a: Int, b: Int) -> String = "int #{a + b}"

def call_sub(a: Int, b: Int) -> String = "int #{a - b}"

def call_mul(a: Int, b: Int) -> String = "int #{a * b}"

def call_div(a: Int, b: Int) -> String = "int #{a / b}"

def call_mod(a: Int, b: Int) -> String = "int #{a % b}"

def call_bit_and(a: Int, b: Int) -> String = "int #{a.bit_and(b)}"

def call_bit_or(a: Int, b: Int) -> String = "int #{a.bit_or(b)}"

def call_bit_xor(a: Int, b: Int) -> String = "int #{a.bit_xor(b)}"

def call_bit_not(a: Int) -> String = "int #{a.bit_not}"

def call_from_int(a: Int) -> String = "text #{a.to_s}"

def call_shift_left(a: Int, b: Int) -> String = "int #{a.shift_left(b)}"

def call_shift_right(a: Int, b: Int) -> String = "int #{a.shift_right(b)}"

def call_shift_right_unsigned(a: Int, b: Int) -> String = "int #{a.shift_right_unsigned(b)}"

def call_eq(a: Int, b: Int) -> String = "bool #{a == b}"

def call_ne(a: Int, b: Int) -> String = "bool #{a != b}"

def call_lt(a: Int, b: Int) -> String = "bool #{a < b}"

def call_le(a: Int, b: Int) -> String = "bool #{a <= b}"

def call_gt(a: Int, b: Int) -> String = "bool #{a > b}"

def call_ge(a: Int, b: Int) -> String = "bool #{a >= b}"

def call_neg(a: Int) -> String = "int #{-a}"

def call_from_list(items: List[Int]) -> String
  found = Bytes.from_list(items)
  return "ok #{bytes_text(found.unwrap!)}" if found.ok?
  "error #{error_text(found)}"
end

def call_unwrap(items: List[Int]) -> String = "bytes #{bytes_text(Bytes.from_list(items).unwrap!)}"

def call_plus(a: Bytes, b: Bytes) -> String = "bytes #{bytes_text(a + b)}"

def call_list_size(xs: List[Int]) -> String = "int #{xs.size}"

def call_list_at(xs: List[Int], i: Int) -> String = "int #{xs[i]}"

def call_list_append(xs: List[Int], v: Int) -> String = "list #{ints_text(xs.push(v))}"

def call_list_plus(a: List[Int], b: List[Int]) -> String = "list #{ints_text(a + b)}"

def call_list_set(xs: List[Int], i: Int, v: Int) -> String = "list #{ints_text(xs.set(i, v))}"

def call_list_reverse(xs: List[Int]) -> String = "list #{ints_text(xs.reverse)}"

def call_list_include(xs: List[Int], v: Int) -> String = "bool #{xs.include?(v)}"

def call_write_u8(value: Int) -> String = "bytes #{bytes_text(Binary.write_u8(value.wrap_uint8))}"

def call_write_i8(value: Int) -> String = "bytes #{bytes_text(Binary.write_i8(value.wrap_int8))}"

def call_write_u16_be(value: Int) -> String = "bytes #{bytes_text(Binary.write_u16_be(value.wrap_uint16))}"

def call_write_u16_le(value: Int) -> String = "bytes #{bytes_text(Binary.write_u16_le(value.wrap_uint16))}"

def call_write_i16_be(value: Int) -> String = "bytes #{bytes_text(Binary.write_i16_be(value.wrap_int16))}"

def call_write_i16_le(value: Int) -> String = "bytes #{bytes_text(Binary.write_i16_le(value.wrap_int16))}"

def call_write_u32_be(value: Int) -> String = "bytes #{bytes_text(Binary.write_u32_be(value.wrap_uint32))}"

def call_write_u32_le(value: Int) -> String = "bytes #{bytes_text(Binary.write_u32_le(value.wrap_uint32))}"

def call_write_i32_be(value: Int) -> String = "bytes #{bytes_text(Binary.write_i32_be(value.wrap_int32))}"

def call_write_i32_le(value: Int) -> String = "bytes #{bytes_text(Binary.write_i32_le(value.wrap_int32))}"

def call_write_u64_be(value: Int) -> String = "bytes #{bytes_text(Binary.write_u64_be(value.wrap_uint64))}"

def call_write_u64_le(value: Int) -> String = "bytes #{bytes_text(Binary.write_u64_le(value.wrap_uint64))}"

def call_write_i64_be(value: Int) -> String = "bytes #{bytes_text(Binary.write_i64_be(value))}"

def call_write_i64_le(value: Int) -> String = "bytes #{bytes_text(Binary.write_i64_le(value))}"

def call_wrap_uint8(a: Int) -> String = "int #{a.wrap_uint8}"

def call_wrap_uint16(a: Int) -> String = "int #{a.wrap_uint16}"

def call_wrap_uint32(a: Int) -> String = "int #{a.wrap_uint32}"

def call_wrap_uint64(a: Int) -> String = "int #{a.wrap_uint64}"

def call_wrap_int8(a: Int) -> String = "int #{a.wrap_int8}"

def call_wrap_int16(a: Int) -> String = "int #{a.wrap_int16}"

def call_wrap_int32(a: Int) -> String = "int #{a.wrap_int32}"

def call_uint8_to_i(a: Int) -> String = "int #{a.wrap_uint8.to_i}"

def call_uint16_to_i(a: Int) -> String = "int #{a.wrap_uint16.to_i}"

def call_uint32_to_i(a: Int) -> String = "int #{a.wrap_uint32.to_i}"

def call_int8_to_i(a: Int) -> String = "int #{a.wrap_int8.to_i}"

def call_int16_to_i(a: Int) -> String = "int #{a.wrap_int16.to_i}"

def call_int32_to_i(a: Int) -> String = "int #{a.wrap_int32.to_i}"

def call_uint64_to_i(a: Int) -> String = "int #{a.wrap_uint64.to_i!}"

def call_uint64_bit_and(a: Int, b: Int) -> String = "int #{a.wrap_uint64.bit_and(b.wrap_uint64)}"

def call_uint64_shift_right(a: Int, n: Int) -> String = "int #{a.wrap_uint64.shift_right(n)}"

def call_sum_range(a: Int, b: Int) -> String = "int #{Loops.sum_range(a, b)}"

def call_sum_empty_range(a: Int) -> String = "bool #{Loops.sum_empty_range(a)}"

def call_small_divisor(a: Int) -> String = "bool #{Loops.small_divisor(a)}"

def call_ten_div_mul(a: Int) -> String = "bool #{Loops.ten_div_mul(a)}"

def call_capped(a: Int, b: Int, c: Int) -> String
  case Records.capped(a, b, c)
    some(v) -> "some #{v}"
    none -> "none"
  end
end

def call_capped_or(a: Int, b: Int, c: Int) -> String = "int #{Records.capped_or(a, b, c)}"

def call_normalize_twice(a: Int, b: Int) -> String = "bool #{Records.normalize_twice(a, b)}"

def call_build_order(a: Int, b: Int) -> String = "int #{Records.build_order(a, b)}"

def call_count_even(a: Int, b: Int) -> String = "int #{Loops.count_even(a, b)}"

def call_first_above(a: Int, b: Int) -> String = result_text(Loops.first_above(a, b))

def call_walk(a: Int, b: Int) -> String = result_text(Loops.walk(a, b))

def call_count_inclusive(a: Int, b: Int) -> String = "int #{Loops.count_inclusive(a, b)}"

def call_grow(n: Int, k: Int) -> String = "int #{Loops.grow(n, k)}"

def call_pairs_to(n: Int, bound: Int) -> String = "int #{Loops.pairs_to(n, bound)}"

def call_walk_from(a: Int, b: Int) -> String = result_text(Loops.walk_from(a, b))

def call_twice(xs: List[Int]) -> String = "list #{ints_text(Loops.twice(xs))}"

def call_prefix_sums(xs: List[Int]) -> String = "list #{ints_text(Loops.prefix_sums(xs))}"

def call_index_of(xs: List[Int], v: Int) -> String = "int #{Loops.index_of(xs, v)}"

def call_unique_reversed(xs: List[Int]) -> String = "list #{ints_text(Loops.unique_reversed(xs))}"

def call_bump(xs: List[Int], i: Int) -> String = "list #{ints_text(Loops.bump(xs, i))}"

def call_member(xs: List[Int], v: Int) -> String = "bool #{Lists.member(xs, v)}"

def call_length_of(xs: List[Int]) -> String = "int #{Lists.length_of(xs)}"

def call_member_agrees(xs: List[Int], v: Int) -> String = "bool #{Lists.member_agrees(xs, v)}"

def call_frame(payload: Bytes) -> String = result_bytes_text(Binary.frame(payload))

def call_length(data: Bytes) -> String = "int #{data.size}"

def call_at(data: Bytes, i: Int) -> String = "int #{data[i]}"

def call_read_u16_le(data: Bytes, offset: Int) -> String = result_text_u16(Binary.read_u16_le(data, offset))

def call_read_u16_be(data: Bytes, offset: Int) -> String = result_text_u16(Binary.read_u16_be(data, offset))

def call_read_u32_le(data: Bytes, offset: Int) -> String = result_text_u32(Binary.read_u32_le(data, offset))

def call_read_u64_le(data: Bytes, offset: Int) -> String = result_text_u64(Binary.read_u64_le(data, offset))

def call_read_i64_le(data: Bytes, offset: Int) -> String = result_text(Binary.read_i64_le(data, offset))

def call_read_i16_le(data: Bytes, offset: Int) -> String = result_text_i16(Binary.read_i16_le(data, offset))

def call_read_i32_le(data: Bytes, offset: Int) -> String = result_text_i32(Binary.read_i32_le(data, offset))

def call_read_u8(data: Bytes, offset: Int) -> String = result_text_u8(Binary.read_u8(data, offset))

def call_read_i8(data: Bytes, offset: Int) -> String = result_text_i8(Binary.read_i8(data, offset))

def call_read_u32_be(data: Bytes, offset: Int) -> String = result_text_u32(Binary.read_u32_be(data, offset))

def call_read_u64_be(data: Bytes, offset: Int) -> String = result_text_u64(Binary.read_u64_be(data, offset))

def call_read_i16_be(data: Bytes, offset: Int) -> String = result_text_i16(Binary.read_i16_be(data, offset))

def call_read_i32_be(data: Bytes, offset: Int) -> String = result_text_i32(Binary.read_i32_be(data, offset))

def call_read_i64_be(data: Bytes, offset: Int) -> String = result_text(Binary.read_i64_be(data, offset))

def call_read_frame_length(data: Bytes, offset: Int, max: Int) -> String
  result_text(Binary.read_frame_length(data, offset, max))
end

# Bytes as a comma list, `-` for none. It never halts.
def bytes_text(data: Bytes) -> String
  return "-" if data.size == 0
  data.to_a.map { |b| b.to_s }.join(",")
end

# `ok BYTES` or `error KIND MESSAGE`. It never halts.
def result_bytes_text(found: Result[Bytes]) -> String
  case found
    ok(data) -> "ok #{bytes_text(data)}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

# `KIND MESSAGE` of a failed Result of Bytes. It never halts.
def error_text(found: Result[Bytes]) -> String
  case found
    ok(_) -> ""
    error(e) -> "#{e.kind} #{e.message}"
  end
end

# The Ints of a comma list (`-` for none), or an error.
def parse_ints(text: String) -> Result[List[Int]]
  items: List[Int] = []
  return ok(items) if text == "-"
  for part in text.split(",")
    items = items.push(try part.to_i)
  end
  ok(items)
end

# Ints as a comma list, `-` for none. It never halts.
def ints_text(items: List[Int]) -> String
  return "-" if items.size == 0
  items.map { |n| n.to_s }.join(",")
end

# The `list_` cases and the list loops: a list of Ints, then Ints, or a second
# list for `list_plus`.
def run_ints_case(name: String, args: List[String]) -> String
  count = 2
  if ["list_size", "list_reverse", "prefix_sums", "unique_reversed", "twice", "length_of"].include?(name)
    count = 1
  elsif name == "list_set"
    count = 3
  end
  return "harness bad case: #{name} with #{args.size} arguments" if args.size != count
  items = parse_ints(args[0])
  return "harness bad Ints: #{args[0]}" if not items.ok?
  xs = items.unwrap!
  if name == "list_plus"
    other = parse_ints(args[1])
    return "harness bad Ints: #{args[1]}" if not other.ok?
    return call_list_plus(xs, other.unwrap!)
  end
  ints: List[Int] = []
  for k in 1...args.size
    value = args[k].to_i
    return "harness bad Int: #{args[k]}" if not value.ok?
    ints = ints.push(value.unwrap!)
  end
  case name
    "list_size" -> call_list_size(xs)
    "list_reverse" -> call_list_reverse(xs)
    "list_at" -> call_list_at(xs, ints[0])
    "list_append" -> call_list_append(xs, ints[0])
    "list_include" -> call_list_include(xs, ints[0])
    "list_set" -> call_list_set(xs, ints[0], ints[1])
    "prefix_sums" -> call_prefix_sums(xs)
    "index_of" -> call_index_of(xs, ints[0])
    "unique_reversed" -> call_unique_reversed(xs)
    "bump" -> call_bump(xs, ints[0])
    "twice" -> call_twice(xs)
    "member" -> call_member(xs, ints[0])
    "length_of" -> call_length_of(xs)
    "member_agrees" -> call_member_agrees(xs, ints[0])
    _ -> "harness bad case: #{name}"
  end
end

# The cases whose arguments are not all Int: a list of Ints, or two Bytes.
def run_list_case(name: String, args: List[String]) -> String
  if name == "plus"
    return "harness bad case: plus with #{args.size} arguments" if args.size != 2
    a = parse_bytes(args[0])
    b = parse_bytes(args[1])
    return "harness bad bytes: #{args[0]} #{args[1]}" if not a.ok? or not b.ok?
    return call_plus(a.unwrap!, b.unwrap!)
  end
  return "harness bad case: #{name} with #{args.size} arguments" if args.size != 1
  items = parse_ints(args[0])
  return "harness bad Ints: #{args[0]}" if not items.ok?
  return call_from_list(items.unwrap!) if name == "from_list"
  call_unwrap(items.unwrap!)
end

# The text of a reader's Result, one function per type of value (a generic
# one cannot interpolate its value). None of them halts.
def result_text(found: Result[Int]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_u8(found: Result[UInt8]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_u16(found: Result[UInt16]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_u32(found: Result[UInt32]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_u64(found: Result[UInt64]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_i8(found: Result[Int8]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_i16(found: Result[Int16]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

def result_text_i32(found: Result[Int32]) -> String
  case found
    ok(n) -> "ok #{n}"
    error(e) -> "error #{e.kind} #{e.message}"
  end
end

# The number of arguments of each function, the first one a Bytes for the
# readers, `length` and `at`; -1 for a name the harness does not know.
def arity(name: String) -> Int
  one = name == "bit_not" or name == "from_int" or name == "length" or name == "neg" or name == "frame"
  one = one or name == "sum_empty_range" or name == "small_divisor"
  one = one or name == "ten_div_mul"
  sized = name.start_with?("wrap_") or name.end_with?("_to_i")
  return 1 if one or sized or name.start_with?("write_")
  two = [
    "add", "sub", "mul", "div", "mod", "bit_and", "bit_or", "bit_xor", "shift_left", "shift_right",
    "shift_right_unsigned", "eq", "ne", "lt", "le", "gt", "ge", "at", "read_u16_le", "read_u16_be", "read_u32_le",
    "read_u64_le", "read_i64_le", "read_i16_le", "read_i32_le", "read_u8", "read_i8", "read_u32_be", "read_u64_be",
    "read_i16_be", "read_i32_be", "read_i64_be", "uint64_bit_and", "uint64_shift_right", "sum_range", "count_even",
    "first_above", "walk", "count_inclusive", "grow", "pairs_to", "walk_from", "normalize_twice", "build_order",
  ]

  return 2 if two.any? do |x| x == name end
  return 3 if name == "read_frame_length" or name == "capped" or name == "capped_or"
  -1
end

def takes_bytes(name: String) -> Bool
  name == "length" or name == "at" or name == "frame" or name.start_with?("read_")
end

# The bytes of a comma list (`-` for none), or an error.
def parse_bytes(text: String) -> Result[Bytes]
  return Bytes.from_list([]) if text == "-"
  items: List[Int] = []
  for part in text.split(",")
    items = items.push(try part.to_i)
  end
  Bytes.from_list(items)
end

# Checks and parses a case, then calls its builtin. Only the `call_` functions
# may halt.
def call_gqa_group(heads: Int, kv: Int) -> String = "int #{ShapeRules.gqa_group(heads, kv)}"

def call_gqa_kv_head(head: Int, group: Int) -> String = "int #{ShapeRules.gqa_kv_head(head, group)}"

def call_gqa_folded_query(q: List[Int], kv: Int) -> String = "list #{ints_text(ShapeRules.gqa_folded_query(q, kv))}"

def call_gqa_scores_shape(q: List[Int], kv: Int, keys: Int) -> String
  "list #{ints_text(ShapeRules.gqa_scores_shape(q, kv, keys))}"
end

def call_gqa_full_scores(q: List[Int], keys: Int) -> String = "list #{ints_text(ShapeRules.gqa_full_scores(q, keys))}"

def call_gqa_context_shape(q: List[Int], kv: Int, dv: Int) -> String
  "list #{ints_text(ShapeRules.gqa_context_shape(q, kv, dv))}"
end

def call_gqa_batch_dims() -> String = "list #{ints_text(ShapeRules.gqa_batch_dims())}"

def call_folded_index(head: Int, position: Int, group: Int, seq: Int) -> String
  "list #{ints_text(ShapeRules.folded_index(head, position, group, seq))}"
end

def call_offset(shape: List[Int], index: List[Int]) -> String = "int #{ShapeRules.offset(shape, index)}"

def call_offset_volume(shape: List[Int]) -> String = "int #{ShapeLaws.offset_volume(shape)}"

def call_volume(shape: List[Int]) -> String = result_text(Shapes.volume(shape))

def call_volume_fits(shape: List[Int]) -> String = "bool #{ShapeLaws.volume_fits(shape)}"

def call_volume_exact(shape: List[Int]) -> String = "bool #{ShapeLaws.volume_exact(shape)}"

def call_windowed_length(length: Int, kernel: Int, stride: Int, padding: Int) -> String
  "int #{Shapes.windowed_length(length, kernel, stride, padding)}"
end

def call_window_valid(length: Int, kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.window_valid(length, kernel, stride, padding)}"
end

def call_windowed_length_counts(length: Int, kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.windowed_length_counts(length, kernel, stride, padding)}"
end

# `window_valid` without its check that the padded length holds a window (`length + 2 * padding >= kernel`):
# `scripts/lawtest.py --self-test` runs the law `windowed_length_counts` under it and requires the law to fail, at
# length 1, kernel 2, stride 2, which counts one window that does not fit. A copy of `window_valid` in
# `ml/shape_laws.agc`: a change there changes it too.
def call_window_valid_unguarded(length: Int, kernel: Int, stride: Int, padding: Int) -> String
  return "bool false" if stride < 1 or padding < 0 or length < 1
  "bool #{kernel >= 0 and length + 2 * padding - kernel < 9223372036854775807}"
end

# `volume_fits` without its check that the product fits: `scripts/lawtest.py --self-test` runs the law `volume_exact`
# under it and requires the law to halt, at a shape whose `volume` is an `error`.
def call_volume_nonneg(shape: List[Int]) -> String
  for d in shape
    return "bool false" if d < 0
  end

  "bool true"
end

def call_conv1d_output_shape(shape: List[Int], out_channels: Int, kernel: Int, stride: Int, padding: Int) -> String
  "list #{ints_text(Shapes.conv1d_output_shape(shape, out_channels, kernel, stride, padding))}"
end

def call_avg_pool1d_output_shape(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> String
  "list #{ints_text(Shapes.avg_pool1d_output_shape(shape, kernel, stride, padding))}"
end

def call_conv2d_output_shape(shape: List[Int], out_channels: Int, kh: Int, kw: Int, stride: Int, padding: Int) -> String
  "list #{ints_text(Shapes.conv2d_output_shape(shape, out_channels, kh, kw, stride, padding))}"
end

def call_pool2d_output_shape(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> String
  "list #{ints_text(Shapes.pool2d_output_shape(shape, kernel, stride, padding))}"
end

def call_window1d_valid(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.window1d_valid(shape, kernel, stride, padding)}"
end

def call_conv1d_valid(shape: List[Int], out_channels: Int, kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.conv1d_valid(shape, out_channels, kernel, stride, padding)}"
end

def call_conv1d_shape_counts(shape: List[Int], out_channels: Int, kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.conv1d_shape_counts(shape, out_channels, kernel, stride, padding)}"
end

def call_avg_pool1d_shape_counts(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.avg_pool1d_shape_counts(shape, kernel, stride, padding)}"
end

def call_window2d_valid(shape: List[Int], kh: Int, kw: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.window2d_valid(shape, kh, kw, stride, padding)}"
end

def call_conv2d_valid(shape: List[Int], out_channels: Int, kh: Int, kw: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.conv2d_valid(shape, out_channels, kh, kw, stride, padding)}"
end

def call_conv2d_shape_counts(shape: List[Int], out_channels: Int, kh: Int, kw: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.conv2d_shape_counts(shape, out_channels, kh, kw, stride, padding)}"
end

def call_pool2d_valid(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.pool2d_valid(shape, kernel, stride, padding)}"
end

def call_pool2d_shape_counts(shape: List[Int], kernel: Int, stride: Int, padding: Int) -> String
  "bool #{ShapeLaws.pool2d_shape_counts(shape, kernel, stride, padding)}"
end

def call_offset_valid(shape: List[Int], index: List[Int]) -> String = "bool #{ShapeLaws.offset_valid(shape, index)}"

def call_split_landing(from: List[Int], to: List[Int], axis: Int, parts: Int) -> String
  "int #{ShapeRules.split_landing(from, to, axis, parts)}"
end

def call_split_holder(shape: List[Int], axis: Int, parts: Int, i: Int) -> String
  "int #{ShapeLaws.split_holder(shape, axis, parts, i)}"
end

def call_split_landing_valid(from: List[Int], to: List[Int], axis: Int, parts: Int, i: Int) -> String
  "bool #{ShapeLaws.split_landing_valid(from, to, axis, parts, i)}"
end

def call_split_landing_keeps_device(from: List[Int], to: List[Int], axis: Int, parts: Int, i: Int) -> String
  "bool #{ShapeLaws.split_landing_keeps_device(from, to, axis, parts, i)}"
end

# The law `split_landing_keeps_device` over two planted bugs of `split_landing`: without its check that `from[axis]`
# splits evenly, and without its check that `to[j]` does. `scripts/lawtest.py --self-test` runs each over the cases of
# the law and requires it to fail. `planted_landing` is a copy of `split_landing` in `tensor/src/shape_rules.agc` at
# `ml-commit`: a bump of `ml-commit` that changes `split_landing` changes it too.
def call_split_landing_unchecked(from: List[Int], to: List[Int], axis: Int, parts: Int, i: Int) -> String
  at = planted_landing(from, to, axis, parts, false, true)
  return "bool true" if at < 0
  "bool #{ShapeLaws.split_holder(to, at, parts, i) == ShapeLaws.split_holder(from, axis, parts, i)}"
end

def call_split_landing_unchecked_to(from: List[Int], to: List[Int], axis: Int, parts: Int, i: Int) -> String
  at = planted_landing(from, to, axis, parts, true, false)
  return "bool true" if at < 0
  "bool #{ShapeLaws.split_holder(to, at, parts, i) == ShapeLaws.split_holder(from, axis, parts, i)}"
end

def planted_landing(from: List[Int], to: List[Int], axis: Int, parts: Int, check_from: Bool, check_to: Bool) -> Int
  return -1 if parts < 1 or axis < 0 or axis >= from.size
  return -1 if check_from and from[axis] % parts != 0
  lead = 1
  for k in 0...axis
    lead = lead * from[k]
  end

  held = 1
  for j in 0...to.size
    if held == lead and to[j] > 1
      return -1 if check_to and to[j] % parts != 0
      return j
    end

    held = held * to[j]
    return -1 if held > lead
  end

  -1
end

def call_offset_in_range(shape: List[Int], index: List[Int]) -> String
  "bool #{ShapeLaws.offset_in_range(shape, index)}"
end

def call_matmul_rhs_contract(transposed: Bool) -> String = "int #{ShapeRules.matmul_rhs_contract(transposed)}"

def call_matmul_lhs_contract() -> String = "int #{ShapeRules.matmul_lhs_contract()}"

def call_matmul_shape(lhs: List[Int], rhs: List[Int], axis: Int) -> String
  "list #{ints_text(ShapeRules.matmul_shape(lhs, rhs, axis))}"
end

def call_batch_matmul_batch(rank: Int) -> String = "list #{ints_text(ShapeRules.batch_matmul_batch(rank))}"

def call_batch_matmul_contract(rank: Int) -> String = "list #{ints_text(ShapeRules.batch_matmul_contract(rank))}"

def call_broadcast_dims(from: Int, to: Int) -> String = "list #{ints_text(ShapeRules.broadcast_dims(from, to))}"

def call_broadcast_mismatch(from: List[Int], to: List[Int]) -> String
  "int #{ShapeRules.broadcast_mismatch(from, to)}"
end

def call_free_slot(used: List[Int], capacity: Int) -> String = "int #{ShapeRules.free_slot(used, capacity)}"

def call_slot_width(highest: Int, capacity: Int) -> String = "int #{ShapeRules.slot_width(highest, capacity)}"

def call_slot_of_row(row: Int) -> String = "int #{ShapeRules.slot_of_row(row)}"

def call_slot_write_index(row: Int, position: Int) -> String
  "list #{ints_text(ShapeRules.slot_write_index(row, position))}"
end

def call_slot_write_axes() -> String = "list #{ints_text(ShapeRules.slot_write_axes())}"

def call_slot_prefill_start(slot: Int) -> String = "list #{ints_text(ShapeRules.slot_prefill_start(slot))}"

def call_slot_range(shape: List[Int], slot: Int) -> String = "list #{ints_text(ShapeRules.slot_range(shape, slot))}"

def call_slots_valid(slots: List[Int], capacity: Int) -> String = "bool #{ShapeRules.slots_valid(slots, capacity)}"

def call_v_head_order(k: Int, v: Int) -> String = "list #{ints_text(ShapeRules.v_head_order(k, v))}"

def call_v_head_inverse(k: Int, v: Int) -> String = "list #{ints_text(ShapeRules.v_head_inverse(k, v))}"

def call_attn_qkv_gate_splits(shape: List[Int], hidden: Int, k: Int, kd: Int, v: Int, vd: Int) -> String
  "list #{ints_text(ShapeRules.attn_qkv_gate_splits(shape, hidden, k, kd, v, vd))}"
end

def call_ssm_qkv_splits(shape: List[Int], k: Int, kd: Int, v: Int, vd: Int) -> String
  "list #{ints_text(ShapeRules.ssm_qkv_splits(shape, k, kd, v, vd))}"
end

def call_ssm_beta_alpha_splits(shape: List[Int], hidden: Int, v: Int) -> String
  "list #{ints_text(ShapeRules.ssm_beta_alpha_splits(shape, hidden, v))}"
end

def call_hc_down_inject_splits(shape: List[Int], hidden: Int, lowrank: Int, streams: Int) -> String
  "list #{ints_text(ShapeRules.hc_down_inject_splits(shape, hidden, lowrank, streams))}"
end

def call_splits_cover(splits: List[Int], total: Int) -> String = "bool #{ShapeRules.splits_cover?(splits, total)}"

def call_tiled_key_head(v_index: Int, k_heads: Int) -> String = "int #{ShapeRules.tiled_key_head(v_index, k_heads)}"

def call_tiled_key_head_valid(v_index: Int, k_heads: Int) -> String
  "bool #{ShapeLaws.tiled_key_head_valid(v_index, k_heads)}"
end

def call_tiled_key_head_in_range(v_index: Int, k_heads: Int) -> String
  "bool #{ShapeLaws.tiled_key_head_in_range(v_index, k_heads)}"
end

def call_tiled_key_heads(k: Int, v: Int) -> String = "list #{ints_text(ShapeRules.tiled_key_heads(k, v))}"

def call_ple_table_offset(base: Int, start: Int) -> String = "int #{ShapeRules.ple_table_offset(base, start)}"

def call_ple_row_bytes(width: Int, block_values: Int, block_bytes: Int) -> String
  "int #{ShapeRules.ple_row_bytes(width, block_values, block_bytes)}"
end

def call_ple_row_offset(table_offset: Int, row_bytes: Int, row_id: Int) -> String
  "int #{ShapeRules.ple_row_offset(table_offset, row_bytes, row_id)}"
end

def call_ple_bad_head(offsets: List[Int], sizes: List[Int], rows: Int) -> String
  "int #{ShapeRules.ple_bad_head(offsets, sizes, rows)}"
end

def call_ple_row_id(mixed: Int, head_size: Int, head_offset: Int) -> String
  "int #{ShapeRules.ple_row_id(mixed, head_size, head_offset)}"
end

def call_ple_row_ids_valid(ids: List[Int], rows: Int) -> String = "bool #{ShapeRules.ple_row_ids_valid?(ids, rows)}"

# The hand model `dot` of Agentica/Model/Matmul.lean against ml's `Reference.matmul`, on Ints that floats hold
# exactly (below 2^53): on axis 1 the weight is transposed first. The result is the shape, then the values.
def call_dot(x_shape: List[Int], xs: List[Int], w_shape: List[Int], ws: List[Int], axis: Int) -> String
  return "harness bad case: dot axis #{axis}" if axis != 0 and axis != 1
  case dot_values(x_shape, xs, w_shape, ws, axis)
    ok(items) -> "list #{ints_text(items)}"
    error(e) -> "harness Reference: #{e.message}"
  end
end

def dot_values(x_shape: List[Int], xs: List[Int], w_shape: List[Int], ws: List[Int], axis: Int) -> Result[List[Int]]
  x = Reference.make(x_shape, Types.Dtype.F64, xs.map { |v| v.to_f })
  w = Reference.make(w_shape, Types.Dtype.F64, ws.map { |v| v.to_f })
  if axis == 1
    w = try Reference.transpose(w)
  end

  t = try Reference.matmul(x, w)
  items = t.shape
  for v in try Reference.data_of(t)
    return error("too large for exact floats: #{v}") if v.abs > 9007199254740992.0
    items = items.push(v.round)
  end

  ok(items)
end

# A case of ml's ShapeRules: each argument parsed by its kind, then the call.
def run_shape_case(name: String, args: List[String]) -> String
  kinds = SHAPE_ARGS[name].split("").select { |c| c != "" }
  return "harness bad case: #{name} with #{args.size} arguments" if args.size != kinds.size
  lists: List[List[Int]] = []
  ints: List[Int] = []
  flags: List[Bool] = []
  for k in 0...kinds.size
    if kinds[k] == "l"
      items = parse_ints(args[k])
      return "harness bad Ints: #{args[k]}" if not items.ok?
      lists = lists.push(items.unwrap!)
    elsif kinds[k] == "i"
      value = args[k].to_i
      return "harness bad Int: #{args[k]}" if not value.ok?
      ints = ints.push(value.unwrap!)
    else
      return "harness bad Bool: #{args[k]}" if args[k] != "true" and args[k] != "false"
      flags = flags.push(args[k] == "true")
    end
  end
  case name
    "gqa_group" -> call_gqa_group(ints[0], ints[1])
    "gqa_kv_head" -> call_gqa_kv_head(ints[0], ints[1])
    "gqa_folded_query" -> call_gqa_folded_query(lists[0], ints[0])
    "gqa_scores_shape" -> call_gqa_scores_shape(lists[0], ints[0], ints[1])
    "gqa_full_scores" -> call_gqa_full_scores(lists[0], ints[0])
    "gqa_context_shape" -> call_gqa_context_shape(lists[0], ints[0], ints[1])
    "gqa_batch_dims" -> call_gqa_batch_dims()
    "folded_index" -> call_folded_index(ints[0], ints[1], ints[2], ints[3])
    "offset" -> call_offset(lists[0], lists[1])
    "offset_volume" -> call_offset_volume(lists[0])
    "volume" -> call_volume(lists[0])
    "volume_fits" -> call_volume_fits(lists[0])
    "volume_exact" -> call_volume_exact(lists[0])
    "windowed_length" -> call_windowed_length(ints[0], ints[1], ints[2], ints[3])
    "window_valid" -> call_window_valid(ints[0], ints[1], ints[2], ints[3])
    "windowed_length_counts" -> call_windowed_length_counts(ints[0], ints[1], ints[2], ints[3])
    "volume_nonneg" -> call_volume_nonneg(lists[0])
    "window_valid_unguarded" -> call_window_valid_unguarded(ints[0], ints[1], ints[2], ints[3])
    "conv1d_output_shape" -> call_conv1d_output_shape(lists[0], ints[0], ints[1], ints[2], ints[3])
    "avg_pool1d_output_shape" -> call_avg_pool1d_output_shape(lists[0], ints[0], ints[1], ints[2])
    "conv2d_output_shape" -> call_conv2d_output_shape(lists[0], ints[0], ints[1], ints[2], ints[3], ints[4])
    "pool2d_output_shape" -> call_pool2d_output_shape(lists[0], ints[0], ints[1], ints[2])
    "window1d_valid" -> call_window1d_valid(lists[0], ints[0], ints[1], ints[2])
    "conv1d_valid" -> call_conv1d_valid(lists[0], ints[0], ints[1], ints[2], ints[3])
    "conv1d_shape_counts" -> call_conv1d_shape_counts(lists[0], ints[0], ints[1], ints[2], ints[3])
    "avg_pool1d_shape_counts" -> call_avg_pool1d_shape_counts(lists[0], ints[0], ints[1], ints[2])
    "window2d_valid" -> call_window2d_valid(lists[0], ints[0], ints[1], ints[2], ints[3])
    "conv2d_valid" -> call_conv2d_valid(lists[0], ints[0], ints[1], ints[2], ints[3], ints[4])
    "conv2d_shape_counts" -> call_conv2d_shape_counts(lists[0], ints[0], ints[1], ints[2], ints[3], ints[4])
    "pool2d_valid" -> call_pool2d_valid(lists[0], ints[0], ints[1], ints[2])
    "pool2d_shape_counts" -> call_pool2d_shape_counts(lists[0], ints[0], ints[1], ints[2])
    "offset_valid" -> call_offset_valid(lists[0], lists[1])
    "offset_in_range" -> call_offset_in_range(lists[0], lists[1])
    "matmul_rhs_contract" -> call_matmul_rhs_contract(flags[0])
    "matmul_lhs_contract" -> call_matmul_lhs_contract()
    "matmul_shape" -> call_matmul_shape(lists[0], lists[1], ints[0])
    "batch_matmul_batch" -> call_batch_matmul_batch(ints[0])
    "batch_matmul_contract" -> call_batch_matmul_contract(ints[0])
    "broadcast_dims" -> call_broadcast_dims(ints[0], ints[1])
    "free_slot" -> call_free_slot(lists[0], ints[0])
    "slot_width" -> call_slot_width(ints[0], ints[1])
    "slot_of_row" -> call_slot_of_row(ints[0])
    "slot_write_index" -> call_slot_write_index(ints[0], ints[1])
    "slot_write_axes" -> call_slot_write_axes()
    "slot_prefill_start" -> call_slot_prefill_start(ints[0])
    "slot_range" -> call_slot_range(lists[0], ints[0])
    "slots_valid" -> call_slots_valid(lists[0], ints[0])
    "v_head_order" -> call_v_head_order(ints[0], ints[1])
    "v_head_inverse" -> call_v_head_inverse(ints[0], ints[1])
    "attn_qkv_gate_splits" -> call_attn_qkv_gate_splits(lists[0], ints[0], ints[1], ints[2], ints[3], ints[4])
    "ssm_qkv_splits" -> call_ssm_qkv_splits(lists[0], ints[0], ints[1], ints[2], ints[3])
    "ssm_beta_alpha_splits" -> call_ssm_beta_alpha_splits(lists[0], ints[0], ints[1])
    "hc_down_inject_splits" -> call_hc_down_inject_splits(lists[0], ints[0], ints[1], ints[2])
    "splits_cover?" -> call_splits_cover(lists[0], ints[0])
    "tiled_key_head" -> call_tiled_key_head(ints[0], ints[1])
    "tiled_key_heads" -> call_tiled_key_heads(ints[0], ints[1])
    "tiled_key_head_valid" -> call_tiled_key_head_valid(ints[0], ints[1])
    "tiled_key_head_in_range" -> call_tiled_key_head_in_range(ints[0], ints[1])
    "ple_table_offset" -> call_ple_table_offset(ints[0], ints[1])
    "ple_row_bytes" -> call_ple_row_bytes(ints[0], ints[1], ints[2])
    "ple_row_offset" -> call_ple_row_offset(ints[0], ints[1], ints[2])
    "ple_bad_head" -> call_ple_bad_head(lists[0], lists[1], ints[0])
    "ple_row_id" -> call_ple_row_id(ints[0], ints[1], ints[2])
    "ple_row_ids_valid?" -> call_ple_row_ids_valid(lists[0], ints[0])
    "dot" -> call_dot(lists[0], lists[1], lists[2], lists[3], ints[0])
    "split_landing" -> call_split_landing(lists[0], lists[1], ints[0], ints[1])
    "split_holder" -> call_split_holder(lists[0], ints[0], ints[1], ints[2])
    "split_landing_valid" -> call_split_landing_valid(lists[0], lists[1], ints[0], ints[1], ints[2])
    "split_landing_keeps_device" -> call_split_landing_keeps_device(lists[0], lists[1], ints[0], ints[1], ints[2])
    "split_landing_unchecked" -> call_split_landing_unchecked(lists[0], lists[1], ints[0], ints[1], ints[2])
    "split_landing_unchecked_to" -> call_split_landing_unchecked_to(lists[0], lists[1], ints[0], ints[1], ints[2])
    _ -> call_broadcast_mismatch(lists[0], lists[1])
  end
end

def run_case(name: String, args: List[String]) -> String
  return run_shape_case(name, args) if SHAPE_ARGS.key?(name)
  return run_list_case(name, args) if name == "from_list" or name == "unwrap" or name == "plus"
  list_loops = ["prefix_sums", "index_of", "unique_reversed", "bump", "twice", "member", "length_of", "member_agrees"]
  return run_ints_case(name, args) if name.start_with?("list_") or list_loops.include?(name)
  return "harness bad case: #{name} with #{args.size} arguments" if arity(name) < 0 or args.size != arity(name)
  ints: List[Int] = []
  first = 0
  data = Bytes.from_list([]).unwrap!
  if takes_bytes(name)
    parsed = parse_bytes(args[0])
    return "harness bad bytes: #{args[0]}" if not parsed.ok?
    data = parsed.unwrap!
    first = 1
  end
  for k in first...args.size
    value = args[k].to_i
    return "harness bad Int: #{args[k]}" if not value.ok?
    ints = ints.push(value.unwrap!)
  end
  if name == "length"
    return call_length(data)
  elsif name == "at"
    return call_at(data, ints[0])
  elsif name == "read_u16_le"
    return call_read_u16_le(data, ints[0])
  elsif name == "read_u16_be"
    return call_read_u16_be(data, ints[0])
  elsif name == "read_u32_le"
    return call_read_u32_le(data, ints[0])
  elsif name == "read_u64_le"
    return call_read_u64_le(data, ints[0])
  elsif name == "read_i64_le"
    return call_read_i64_le(data, ints[0])
  elsif name == "read_i16_le"
    return call_read_i16_le(data, ints[0])
  elsif name == "read_i32_le"
    return call_read_i32_le(data, ints[0])
  elsif name == "read_u8"
    return call_read_u8(data, ints[0])
  elsif name == "read_i8"
    return call_read_i8(data, ints[0])
  elsif name == "read_u32_be"
    return call_read_u32_be(data, ints[0])
  elsif name == "read_u64_be"
    return call_read_u64_be(data, ints[0])
  elsif name == "read_i16_be"
    return call_read_i16_be(data, ints[0])
  elsif name == "read_i32_be"
    return call_read_i32_be(data, ints[0])
  elsif name == "read_i64_be"
    return call_read_i64_be(data, ints[0])
  elsif name == "read_frame_length"
    return call_read_frame_length(data, ints[0], ints[1])
  elsif name == "bit_not"
    return call_bit_not(ints[0])
  elsif name == "neg"
    return call_neg(ints[0])
  elsif name == "sum_empty_range"
    return call_sum_empty_range(ints[0])
  elsif name == "small_divisor"
    return call_small_divisor(ints[0])
  elsif name == "ten_div_mul"
    return call_ten_div_mul(ints[0])
  elsif name == "write_u8"
    return call_write_u8(ints[0])
  elsif name == "write_i8"
    return call_write_i8(ints[0])
  elsif name == "write_u16_be"
    return call_write_u16_be(ints[0])
  elsif name == "write_u16_le"
    return call_write_u16_le(ints[0])
  elsif name == "write_i16_be"
    return call_write_i16_be(ints[0])
  elsif name == "write_i16_le"
    return call_write_i16_le(ints[0])
  elsif name == "write_u32_be"
    return call_write_u32_be(ints[0])
  elsif name == "write_u32_le"
    return call_write_u32_le(ints[0])
  elsif name == "write_i32_be"
    return call_write_i32_be(ints[0])
  elsif name == "write_i32_le"
    return call_write_i32_le(ints[0])
  elsif name == "write_u64_be"
    return call_write_u64_be(ints[0])
  elsif name == "write_u64_le"
    return call_write_u64_le(ints[0])
  elsif name == "write_i64_be"
    return call_write_i64_be(ints[0])
  elsif name == "write_i64_le"
    return call_write_i64_le(ints[0])
  elsif name == "frame"
    return call_frame(data)
  elsif name == "from_int"
    return call_from_int(ints[0])
  elsif name == "wrap_uint8"
    return call_wrap_uint8(ints[0])
  elsif name == "wrap_uint16"
    return call_wrap_uint16(ints[0])
  elsif name == "wrap_uint32"
    return call_wrap_uint32(ints[0])
  elsif name == "wrap_uint64"
    return call_wrap_uint64(ints[0])
  elsif name == "wrap_int8"
    return call_wrap_int8(ints[0])
  elsif name == "wrap_int16"
    return call_wrap_int16(ints[0])
  elsif name == "wrap_int32"
    return call_wrap_int32(ints[0])
  elsif name == "uint8_to_i"
    return call_uint8_to_i(ints[0])
  elsif name == "uint16_to_i"
    return call_uint16_to_i(ints[0])
  elsif name == "uint32_to_i"
    return call_uint32_to_i(ints[0])
  elsif name == "int8_to_i"
    return call_int8_to_i(ints[0])
  elsif name == "int16_to_i"
    return call_int16_to_i(ints[0])
  elsif name == "int32_to_i"
    return call_int32_to_i(ints[0])
  elsif name == "uint64_to_i"
    return call_uint64_to_i(ints[0])
  end
  a = ints[0]
  b = ints[1]
  return call_normalize_twice(a, b) if name == "normalize_twice"
  return call_build_order(a, b) if name == "build_order"
  return call_capped(a, b, ints[2]) if name == "capped"
  return call_capped_or(a, b, ints[2]) if name == "capped_or"
  if name == "sum_range"
    return call_sum_range(a, b)
  elsif name == "count_even"
    return call_count_even(a, b)
  elsif name == "first_above"
    return call_first_above(a, b)
  elsif name == "walk"
    return call_walk(a, b)
  elsif name == "count_inclusive"
    return call_count_inclusive(a, b)
  elsif name == "grow"
    return call_grow(a, b)
  elsif name == "pairs_to"
    return call_pairs_to(a, b)
  elsif name == "walk_from"
    return call_walk_from(a, b)
  elsif name == "uint64_bit_and"
    return call_uint64_bit_and(a, b)
  elsif name == "uint64_shift_right"
    return call_uint64_shift_right(a, b)
  elsif name == "add"
    return call_add(a, b)
  elsif name == "sub"
    return call_sub(a, b)
  elsif name == "mul"
    return call_mul(a, b)
  elsif name == "div"
    return call_div(a, b)
  elsif name == "mod"
    return call_mod(a, b)
  elsif name == "bit_and"
    return call_bit_and(a, b)
  elsif name == "bit_or"
    return call_bit_or(a, b)
  elsif name == "bit_xor"
    return call_bit_xor(a, b)
  elsif name == "shift_left"
    return call_shift_left(a, b)
  elsif name == "shift_right"
    return call_shift_right(a, b)
  elsif name == "shift_right_unsigned"
    return call_shift_right_unsigned(a, b)
  elsif name == "eq"
    return call_eq(a, b)
  elsif name == "ne"
    return call_ne(a, b)
  elsif name == "lt"
    return call_lt(a, b)
  elsif name == "le"
    return call_le(a, b)
  elsif name == "gt"
    return call_gt(a, b)
  end
  call_ge(a, b)
end

# Runs the case of one line of the cases file whose id is at least `start`. Only `call_` functions may halt.
def run_line(line: String, start: Int) -> Void
  fields = line.split("\t")
  if line == "" or fields.size != 4
    if line != ""
      puts("harness bad line: #{line}")
    end
    return
  end

  id = fields[0].to_i
  if not id.ok?
    puts("harness bad id: #{line}")
    return
  end

  if id.unwrap! >= start
    case_args: List[String] = []
    if fields[2] != ""
      case_args = fields[2].split(" ")
    end
    found = run_case(fields[1], case_args)
    puts("#{id.unwrap!}\t#{found}")
    IO.flush()
  end
end

# The cases file is read a line at a time: it is over the 1 MiB that `File.read_text` reads.
def main() -> Void
  args = System.args()
  if args.size != 2
    puts("harness usage: run.agc CASES.tsv START")
    return
  end

  start = args[1].to_i
  if not start.ok?
    puts("harness cannot read #{args[0]} or start #{args[1]}")
    return
  end

  read = File.each_line(args[0], 1048576) do |line|
    run_line(line, start.unwrap!)
    ok()
  end
  if not read.ok?
    puts("harness cannot read #{args[0]} or start #{args[1]}")
  end
end
