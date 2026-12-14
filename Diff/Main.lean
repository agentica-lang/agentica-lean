import Agentica

/-!
# The cases of the differential test

`lake exe diffcases` prints one line per case, tab-separated:

    id  function  arguments  expected

It is the only source of cases: `diff/run.agc` reads the same lines, runs each
case on agentica, and `scripts/difftest.py` compares. An argument is an `Int`
in decimal, or a `Bytes` as a comma list (`-` for no bytes). The expected
result is one of:

- `int N`, `bool B`, `text S`, `list ITEMS`: a value that cannot halt (a
  `List[Int]` as a comma list, `-` for none);
- `halt CODE`: a runtime error, by its diagnostic code (never its message);
- `ok N`, `error KIND MESSAGE`: a `Result`. The kind and the message of its
  `Error` are values the function documents, so both are compared (a kind is
  a dotted name, with no space).

Nothing is escaped: no argument or result may hold a tab or a newline. A
future `String` function needs an escape on both sides first.
-/

open Agentica

/-- A case: the function name, its arguments as text, the expected result. -/
structure Case where
  fn : String
  args : List String
  expected : String

def showInt (a : AInt) : String := toString a.bits.toInt

def showM (r : M AInt) : String :=
  match r with
  | .ok v => s!"int {showInt v}"
  | .error e => s!"halt {e.code}"

def showU {w : Nat} (x : AUnsigned w) : String := toString x.bits.toNat

def showS {w : Nat} (x : ASigned w) : String := toString x.bits.toInt

def showMWith {α : Type} (text : α → String) (r : M α) : String :=
  match r with
  | .ok v => s!"int {text v}"
  | .error e => s!"halt {e.code}"

def showResultWith {α : Type} (text : α → String) (r : M (Result α)) : String :=
  match r with
  | .ok (.ok v) => s!"ok {text v}"
  | .ok (.error e) => s!"error {e.kind} {e.message}"
  | .error e => s!"halt {e.code}"

def showResult (r : M (Result AInt)) : String := showResultWith showInt r

def showBytes (b : List UInt8) : String :=
  if b.isEmpty then "-" else ",".intercalate (b.map (toString ·.toNat))

def showInts (xs : List Int) : String :=
  if xs.isEmpty then "-" else ",".intercalate (xs.map toString)

def showBytesResult (r : Result Bytes) : String :=
  match r with
  | .ok b => s!"ok {showBytes b.data.toList}"
  | .error e => s!"error {e.kind} {e.message}"

def showUnwrap (r : M Bytes) : String :=
  match r with
  | .ok b => s!"bytes {showBytes b.data.toList}"
  | .error e => s!"halt {e.code}"

def showList (xs : List AInt) : String := s!"list {showInts (xs.map (·.bits.toInt))}"

def showBoolM (r : M Bool) : String :=
  match r with
  | .ok b => s!"bool {b}"
  | .error e => s!"halt {e.code}"

def showListM (r : M (List AInt)) : String :=
  match r with
  | .ok xs => showList xs
  | .error e => s!"halt {e.code}"

/-- The builtins of `List[Int]` (`Agentica/Prelude/List/`) on the list `xs`,
an index `i`, a value `v` and a second list `ys`. -/
def listIntCases (xs : List Int) (i v : Int) (ys : List Int) : List Case :=
  let l := xs.map AInt.ofInt
  let a := showInts xs
  [{ fn := "list_size", args := [a], expected := s!"int {showInt (Agentica.List.size l)}" },
   { fn := "list_at", args := [a, toString i], expected := showM (Agentica.List.at l (AInt.ofInt i)) },
   { fn := "list_append", args := [a, toString v],
     expected := showList (Agentica.List.append l (AInt.ofInt v)) },
   { fn := "list_plus", args := [a, showInts ys],
     expected := showList (Agentica.List.plus l (ys.map AInt.ofInt)) },
   { fn := "list_set", args := [a, toString i, toString v],
     expected := showListM (Agentica.List.set l (AInt.ofInt i) (AInt.ofInt v)) },
   { fn := "list_reverse", args := [a], expected := showList (Agentica.List.reverse l) },
   { fn := "list_include", args := [a, toString v],
     expected := s!"bool {List.include? l (AInt.ofInt v)}" }]

def toBytes (b : List UInt8) : Bytes :=
  if h : b.toArray.size < 2 ^ 63 then ⟨b.toArray, h⟩ else ⟨#[], by decide⟩

def intMax : Int := 9223372036854775807
def intMin : Int := -9223372036854775808

/-- The values that the edge cases of every function start from. -/
def edges : List Int :=
  [0, 1, -1, 2, 255, 256, 4294967296, -4294967296, intMax, intMax - 1, intMin, intMin + 1]

/-- Shift counts: negative, 0, inside, 63, 64 and above, and the extremes. -/
def counts : List Int := [-1, 0, 1, 8, 63, 64, 65, 100, intMax, intMin]

/-- Shifted values, with and without the sign bit. -/
def shifted : List Int := [0, 1, -1, 5, -7, intMax, intMin, intMin + 1, 255]

/-- SplitMix64: a fixed seed gives the same cases on every run. -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A random `Int`: the full range, or a small value, half of the time each. -/
def randomInt (s : UInt64) : Int × UInt64 :=
  let (a, s) := next s
  let (b, s) := next s
  if a % 2 == 0 then ((BitVec.ofNat 64 b.toNat).toInt, s)
  else ((b % 2001).toNat - 1000, s)

/-- A random value in `[lo, lo + span)`. -/
def randomIn (s : UInt64) (lo : Int) (span : Nat) : Int × UInt64 :=
  let (a, s) := next s
  (lo + (a.toNat % span), s)

/-- Up to 8 Ints, most of them bytes, some just outside, a few anything. -/
def randomInts (s : UInt64) : List Int × UInt64 := Id.run do
  let (n, s0) := next s
  let mut s := s0
  let mut out : List Int := []
  for _ in [0:(n.toNat % 9)] do
    let (k, s1) := next s
    let (x, s2) := if k % 16 == 0 then randomInt s1 else randomIn s1 (-2) 260
    s := s2
    out := out ++ [x]
  return (out, s)

def randomBytes (s : UInt64) : List UInt8 × UInt64 := Id.run do
  let (n, s0) := next s
  let mut s := s0
  let mut out : List UInt8 := []
  for _ in [0:(n.toNat % 13)] do
    let (b, s') := next s
    s := s'
    out := out ++ [b.toUInt8]
  return (out, s)

def binaryInt : List (String × (AInt → AInt → M AInt)) :=
  [("add", AInt.add), ("sub", AInt.sub), ("shift_left", AInt.shift_left),
   ("shift_right", AInt.shift_right), ("shift_right_unsigned", AInt.shift_right_unsigned)]

/-- `*`, `/` and `%`: the edges of each are in `edges` (0, -1, `MIN`, `MAX`). -/
def mulDiv : List (String × (AInt → AInt → M AInt)) :=
  [("mul", AInt.mul), ("div", AInt.div), ("mod", AInt.mod)]

def binaryPure : List (String × (AInt → AInt → AInt)) :=
  [("bit_and", AInt.bit_and), ("bit_or", AInt.bit_or), ("bit_xor", AInt.bit_xor)]

def compares : List (String × (AInt → AInt → Bool)) :=
  [("eq", AInt.eq), ("ne", AInt.ne), ("lt", AInt.lt), ("le", AInt.le), ("gt", AInt.gt),
   ("ge", AInt.ge)]

def binaryCase (fn : String) (a b : Int) (expected : String) : Case :=
  { fn, args := [toString a, toString b], expected }

def intCases (fn : String) (f : AInt → AInt → M AInt) (a b : Int) : Case :=
  binaryCase fn a b (showM (f (AInt.ofInt a) (AInt.ofInt b)))

def pureCases (fn : String) (f : AInt → AInt → AInt) (a b : Int) : Case :=
  binaryCase fn a b s!"int {showInt (f (AInt.ofInt a) (AInt.ofInt b))}"

def compareCase (fn : String) (f : AInt → AInt → Bool) (a b : Int) : Case :=
  binaryCase fn a b s!"bool {f (AInt.ofInt a) (AInt.ofInt b)}"

/-- `Bytes.from_list` and `unwrap!` of it on a list of Ints. -/
def listCases (xs : List Int) : List Case :=
  let items := xs.map AInt.ofInt
  [{ fn := "from_list", args := [showInts xs], expected := showBytesResult (Bytes.from_list items) },
   { fn := "unwrap", args := [showInts xs],
     expected := showUnwrap (Result.unwrap! (Bytes.from_list items)) }]

/-- The writers of `std/binary`. Each takes a sized type: a case gives an
`Int`, and both sides wrap it to the type first (`Int.wrap_*`). -/
def writers : List (String × (AInt → M Bytes)) :=
  [("write_u8", fun a => Std.Binary.write_u8 (AInt.wrap_uint8 a)),
   ("write_i8", fun a => Std.Binary.write_i8 (AInt.wrap_int8 a)),
   ("write_u16_be", fun a => Std.Binary.write_u16_be (AInt.wrap_uint16 a)),
   ("write_u16_le", fun a => Std.Binary.write_u16_le (AInt.wrap_uint16 a)),
   ("write_i16_be", fun a => Std.Binary.write_i16_be (AInt.wrap_int16 a)),
   ("write_i16_le", fun a => Std.Binary.write_i16_le (AInt.wrap_int16 a)),
   ("write_u32_be", fun a => Std.Binary.write_u32_be (AInt.wrap_uint32 a)),
   ("write_u32_le", fun a => Std.Binary.write_u32_le (AInt.wrap_uint32 a)),
   ("write_i32_be", fun a => Std.Binary.write_i32_be (AInt.wrap_int32 a)),
   ("write_i32_le", fun a => Std.Binary.write_i32_le (AInt.wrap_int32 a)),
   ("write_u64_be", fun a => Std.Binary.write_u64_be (AInt.wrap_uint64 a)),
   ("write_u64_le", fun a => Std.Binary.write_u64_le (AInt.wrap_uint64 a)),
   ("write_i64_be", Std.Binary.write_i64_be),
   ("write_i64_le", Std.Binary.write_i64_le)]

def showBytesM (r : M (Result Bytes)) : String :=
  match r with
  | .ok r => showBytesResult r
  | .error e => s!"halt {e.code}"

def writerCases (a : Int) : List Case :=
  writers.map fun (fn, f) => { fn, args := [toString a], expected := showUnwrap (f (AInt.ofInt a)) }

/-- The builtins of the sized types (`Agentica/Prelude/Sized.lean`): the wraps,
`to_i` of each narrow type after its wrap, and the `UInt64` ones on the wrap
of an `Int`. -/
def sizedCases (a : Int) : List Case :=
  let x := AInt.ofInt a
  let u := AInt.wrap_uint64 x
  let one := fun (fn : String) (v : String) => ({ fn, args := [toString a], expected := v } : Case)
  [one "wrap_uint8" s!"int {showU (AInt.wrap_uint8 x)}",
   one "wrap_uint16" s!"int {showU (AInt.wrap_uint16 x)}",
   one "wrap_uint32" s!"int {showU (AInt.wrap_uint32 x)}",
   one "wrap_uint64" s!"int {showU u}",
   one "wrap_int8" s!"int {showS (AInt.wrap_int8 x)}",
   one "wrap_int16" s!"int {showS (AInt.wrap_int16 x)}",
   one "wrap_int32" s!"int {showS (AInt.wrap_int32 x)}",
   one "uint8_to_i" s!"int {showInt (AInt.wrap_uint8 x).to_i}",
   one "uint16_to_i" s!"int {showInt (AInt.wrap_uint16 x).to_i}",
   one "uint32_to_i" s!"int {showInt (AInt.wrap_uint32 x).to_i}",
   one "int8_to_i" s!"int {showInt (AInt.wrap_int8 x).to_i}",
   one "int16_to_i" s!"int {showInt (AInt.wrap_int16 x).to_i}",
   one "int32_to_i" s!"int {showInt (AInt.wrap_int32 x).to_i}",
   one "uint64_to_i" (showM (AUInt64.to_i! u))]

/-- The two `UInt64` builtins with a second argument. -/
def uint64Cases (a b n : Int) : List Case :=
  let u := AInt.wrap_uint64 (AInt.ofInt a)
  [{ fn := "uint64_bit_and", args := [toString a, toString b],
     expected := s!"int {showU (AUInt64.bit_and u (AInt.wrap_uint64 (AInt.ofInt b)))}" },
   { fn := "uint64_shift_right", args := [toString a, toString n],
     expected := showMWith showU (AUInt64.shift_right u (AInt.ofInt n)) }]

def frameCase (b : List UInt8) : Case :=
  { fn := "frame", args := [showBytes b], expected := showBytesM (Std.Binary.frame (toBytes b)) }

def plusCase (a b : List UInt8) : Case :=
  { fn := "plus", args := [showBytes a, showBytes b],
    expected := s!"bytes {showBytes (Bytes.plus (toBytes a) (toBytes b)).data.toList}" }

def unaryCases (a : Int) : List Case :=
  [{ fn := "neg", args := [toString a], expected := showM (AInt.neg (AInt.ofInt a)) },
   { fn := "bit_not", args := [toString a],
     expected := s!"int {showInt (AInt.bit_not (AInt.ofInt a))}" },
   { fn := "from_int", args := [toString a],
     expected := s!"text {String.from_int (AInt.ofInt a)}" }]

/-- The loops of `samples/loops.agc`, as `translator/` writes them
(`Agentica/Samples/Loops.lean`). The ranges stay small: the Lean model lists
every value of a range. -/
def loopCases (a b : Int) : List Case :=
  let x := AInt.ofInt a
  let y := AInt.ofInt b
  [{ fn := "sum_range", args := [toString a, toString b],
     expected := showM (Samples.Loops.sum_range x y) },
   -- The law of `samples/loops.agc`: one `Int`, the pair's first.
   { fn := "sum_empty_range", args := [toString a],
     expected := showBoolM (Samples.Loops.sum_empty_range x) },
   -- The law with a precondition and its precondition: one `Int`, the pair's
   -- first. At `a = 0` the law halts with a division by zero.
   { fn := "small_divisor", args := [toString a],
     expected := showBoolM (Samples.Loops.small_divisor x) },
   { fn := "ten_div_mul", args := [toString a],
     expected := showBoolM (Samples.Loops.ten_div_mul x) },
   { fn := "count_even", args := [toString a, toString b],
     expected := showM (Samples.Loops.count_even x y) },
   { fn := "first_above", args := [toString a, toString b],
     expected := showResult (Samples.Loops.first_above x y) },
   { fn := "walk", args := [toString a, toString b],
     expected := showResult (Samples.Loops.walk x y) },
   { fn := "count_inclusive", args := [toString a, toString b],
     expected := showM (Samples.Loops.count_inclusive x y) },
   { fn := "grow", args := [toString a, toString b], expected := showM (Samples.Loops.grow x y) },
   { fn := "pairs_to", args := [toString a, toString b],
     expected := showM (Samples.Loops.pairs_to x y) },
   { fn := "walk_from", args := [toString a, toString b],
     expected := showResult (Samples.Loops.walk_from x y) }]

/-- The list loops of `samples/loops.agc` on the list `xs`, an index `i` and a
value `v`. -/
def loopListCases (xs : List Int) (i v : Int) : List Case :=
  let l := xs.map AInt.ofInt
  let a := showInts xs
  [{ fn := "prefix_sums", args := [a], expected := showListM (Samples.Loops.prefix_sums l) },
   { fn := "index_of", args := [a, toString v],
     expected := showM (Samples.Loops.index_of l (AInt.ofInt v)) },
   { fn := "unique_reversed", args := [a],
     expected := showListM (Samples.Loops.unique_reversed l) },
   { fn := "bump", args := [a, toString i],
     expected := showListM (Samples.Loops.bump l (AInt.ofInt i)) },
   { fn := "twice", args := [a], expected := showListM (Samples.Loops.twice l) },
   -- The structural recursions of `samples/lists.agc`.
   { fn := "member", args := [a, toString v],
     expected := showBoolM (Samples.Lists.member l (AInt.ofInt v)) },
   { fn := "length_of", args := [a], expected := showM (Samples.Lists.length_of l) },
   { fn := "member_agrees", args := [a, toString v],
     expected := showBoolM (Samples.Lists.member_agrees l (AInt.ofInt v)) }]

/-- The other readers of `std/binary`, as `translator/` writes them
(`Agentica/Std/Binary.lean`), each with the text of its result. -/
def readers : List (String × (Bytes → AInt → String)) :=
  [("read_u16_be", fun b i => showResultWith showU (Std.Binary.read_u16_be b i)),
   ("read_u32_le", fun b i => showResultWith showU (Std.Binary.read_u32_le b i)),
   ("read_u64_le", fun b i => showResultWith showU (Std.Binary.read_u64_le b i)),
   ("read_i64_le", fun b i => showResult (Std.Binary.read_i64_le b i)),
   ("read_i16_le", fun b i => showResultWith showS (Std.Binary.read_i16_le b i)),
   ("read_i32_le", fun b i => showResultWith showS (Std.Binary.read_i32_le b i)),
   ("read_u8", fun b i => showResultWith showU (Std.Binary.read_u8 b i)),
   ("read_i8", fun b i => showResultWith showS (Std.Binary.read_i8 b i)),
   ("read_u32_be", fun b i => showResultWith showU (Std.Binary.read_u32_be b i)),
   ("read_u64_be", fun b i => showResultWith showU (Std.Binary.read_u64_be b i)),
   ("read_i16_be", fun b i => showResultWith showS (Std.Binary.read_i16_be b i)),
   ("read_i32_be", fun b i => showResultWith showS (Std.Binary.read_i32_be b i)),
   ("read_i64_be", fun b i => showResult (Std.Binary.read_i64_be b i))]

def bytesCases (b : List UInt8) (i : Int) : List Case :=
  let bytes := toBytes b
  [{ fn := "length", args := [showBytes b], expected := s!"int {showInt (Bytes.length bytes)}" },
   { fn := "at", args := [showBytes b, toString i],
     expected := showM (Bytes.at bytes (AInt.ofInt i)) },
   { fn := "read_u16_le", args := [showBytes b, toString i],
     expected := showResultWith showU (Std.Binary.read_u16_le bytes (AInt.ofInt i)) }] ++
  readers.map (fun (fn, f) =>
    { fn, args := [showBytes b, toString i], expected := f bytes (AInt.ofInt i) }) ++
  -- A frame limit below, at and above the length, and the edges.
  [-1, 0, 1, 258, 33554432, 4294967295, intMax, intMin].map fun m =>
    { fn := "read_frame_length", args := [showBytes b, toString i, toString m],
      expected := showResult (Std.Binary.read_frame_length bytes (AInt.ofInt i) (AInt.ofInt m)) }

namespace Shape

open Agentica.Ml.Tensor.ShapeRules
open Agentica.Ml.Tensor

def ints (xs : List Int) : List AInt := xs.map AInt.ofInt

def int (n : Int) : AInt := AInt.ofInt n

def mk (fn : String) (args : List String) (expected : String) : Case :=
  { fn := fn, args := args, expected := expected }

/-- `volume` of ml's `shapes.agc`, its precondition and its law. A negative
dimension and a product past `Int.MAX` reach the two cutoffs of `volume`
(`halt CUTOFF`), which `scripts/difftest.py` does not compare with Lean but
checks against Python's exact integers. -/
def volumeCases (s : List Int) : List Case :=
  [mk "volume" [showInts s] (showResult (Agentica.Ml.Tensor.Shapes.volume (ints s))),
   mk "volume_fits" [showInts s]
     (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.volume_fits (ints s))),
   mk "volume_exact" [showInts s]
     (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.volume_exact (ints s)))]

/-- Shapes around the edge of `Int.MAX`: products that just fit, that just
overflow, a zero after an overflowing prefix (`offset_volume` halts, `volume`
gives 0), and a negative dimension before and after. -/
def volumeEdgeShapes : List (List Int) :=
  [[3037000499, 3037000499], [3037000500, 3037000500], [4294967296, 2147483647], [4294967296, 2147483648],
   [4611686018427387903, 2], [4611686018427387904, 2], [intMax, 1], [1, intMax], [intMax, intMax, 0],
   [0, intMax, intMax], [3, 3074457345618258602], [3, 3074457345618258603], [2, 2, 2305843009213693952],
   [2, 2, 2305843009213693951], [-1, 0], [0, -1], [intMax, intMax, -1], [1, 1, 1, 1], [7, 0, 5, 0]]

/-- The window arithmetic of a length `l`, kernel `k`, stride `s` and padding
`p`: the count, its precondition and its law. No range is built from them. -/
def windowArith (l k s p : Int) : List Case :=
  let a := [toString l, toString k, toString s, toString p]
  [mk "windowed_length" a
     (showM (Agentica.Ml.Tensor.Shapes.windowed_length (int l) (int k) (int s) (int p))),
   mk "window_valid" a
     (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.window_valid (int l) (int k) (int s) (int p))),
   mk "windowed_length_counts" a
     (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.windowed_length_counts (int l) (int k) (int s) (int p)))]

/-- The output shapes of a `conv1d`, `avg_pool1d`, `conv2d` and `pool2d` over
`shape`, with their preconditions and laws. The `conv2d` kernel is `k` by
`k + 1`. A shape has at most four axes, so every range is tiny. -/
def windowShapes (shape : List Int) (oc k s p : Int) : List Case :=
  let sh := showInts shape
  let a1 := [sh, toString k, toString s, toString p]
  let c1 := [sh, toString oc, toString k, toString s, toString p]
  let kw := k + 1
  let a2 := [sh, toString k, toString kw, toString s, toString p]
  let c2 := [sh, toString oc, toString k, toString kw, toString s, toString p]
  [mk "conv1d_output_shape" c1 (showListM (Shapes.conv1d_output_shape (ints shape) (int oc) (int k) (int s) (int p))),
   mk "avg_pool1d_output_shape" a1 (showListM (Shapes.avg_pool1d_output_shape (ints shape) (int k) (int s) (int p))),
   mk "conv2d_output_shape" c2
     (showListM (Shapes.conv2d_output_shape (ints shape) (int oc) (int k) (int kw) (int s) (int p))),
   mk "pool2d_output_shape" a1 (showListM (Shapes.pool2d_output_shape (ints shape) (int k) (int s) (int p))),
   mk "window1d_valid" a1 (showBoolM (Laws.window1d_valid (ints shape) (int k) (int s) (int p))),
   mk "conv1d_valid" c1 (showBoolM (Laws.conv1d_valid (ints shape) (int oc) (int k) (int s) (int p))),
   mk "conv1d_shape_counts" c1 (showBoolM (Laws.conv1d_shape_counts (ints shape) (int oc) (int k) (int s) (int p))),
   mk "avg_pool1d_shape_counts" a1 (showBoolM (Laws.avg_pool1d_shape_counts (ints shape) (int k) (int s) (int p))),
   mk "window2d_valid" a2 (showBoolM (Laws.window2d_valid (ints shape) (int k) (int kw) (int s) (int p))),
   mk "conv2d_valid" c2 (showBoolM (Laws.conv2d_valid (ints shape) (int oc) (int k) (int kw) (int s) (int p))),
   mk "conv2d_shape_counts" c2
     (showBoolM (Laws.conv2d_shape_counts (ints shape) (int oc) (int k) (int kw) (int s) (int p))),
   mk "pool2d_valid" a1 (showBoolM (Laws.pool2d_valid (ints shape) (int k) (int s) (int p))),
   mk "pool2d_shape_counts" a1 (showBoolM (Laws.pool2d_shape_counts (ints shape) (int k) (int s) (int p)))]

/-- Windows: lengths, kernels, strides and paddings around every guard (a
length of 0 and 1, a kernel past the padded length, a stride of 0, a negative
padding), then shapes of rank 0 to 4, and the edges of `Int`. -/
def windowCases : List Case := Id.run do
  let mut out : List Case := []
  for l in [-1, 0, 1, 2, 5, 8] do
    for k in [-1, 0, 1, 2, 3] do
      for s in [0, 1, 2, 3] do
        for p in [-1, 0, 2] do
          out := out ++ windowArith l k s p
  -- Past `Int.MAX`: the padding doubled, the length plus the padding, the count plus one.
  for (l, k, s, p) in ([(1, 0, 1, intMax), (1, 0, 1, 4611686018427387904), (intMax, 0, 1, 1), (intMax, 0, 1, 0),
      (intMax - 1, 0, 1, 0), (intMax, 1, 1, 0), (intMax, 0, intMax, 0), (1, intMax, 1, 0), (1, intMin, 2, 0),
      (4611686018427387903, 2, 2, 2305843009213693951)] : List (Int × Int × Int × Int)) do
    out := out ++ windowArith l k s p
  let shapes : List (List Int) := [[], [7], [2, 5], [1, 2, 9], [2, 3, 4, 5], [1, 2, 8, 8]]
  for shape in shapes do
    for oc in [3] do
      for k in [1, 2, 3] do
        for s in [1, 2] do
          for p in [0, 1] do
            out := out ++ windowShapes shape oc k s p
  for (shape, oc, k, s, p) in ([([1, 2, intMax], 3, 0, 1, 0), ([2, intMax], 1, 1, 1, 0), ([2, 3, 4, 5], 1, 2, 0, 0),
      ([2, 3, 4, 5], 1, 2, 1, -1), ([1, 2, 1], 3, 2, 2, 0), ([1, 1, 1, 1], 2, 3, 1, 1)] :
      List (List Int × Int × Int × Int × Int)) do
    out := out ++ windowShapes shape oc k s p
  return out

/-- `split_landing` of a reshape of `f` to `t`, the device of an element
before and after it, the law and its precondition, at the elements `is`. -/
def splitCase (f t : List Int) (axis parts : Int) (is : List Int) : List Case := Id.run do
  let args := [showInts f, showInts t, toString axis, toString parts]
  let mut out := [mk "split_landing" args
    (showM (split_landing (ints f) (ints t) (int axis) (int parts)))]
  for i in is do
    -- `split_holder` walks `axis + 1...f.size`, which the Lean range lists in
    -- full: an axis far below the shape, like `intMin`, would list ~2^63.
    if -(f.length + 2 : Int) ≤ axis then
      out := out ++ [mk "split_holder" [showInts f, toString axis, toString parts, toString i]
        (showM (Agentica.Ml.Tensor.ShapeRules.Laws.split_holder (ints f) (int axis) (int parts) (int i)))]
    out := out ++
      [mk "split_landing_valid" (args ++ [toString i])
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.split_landing_valid (ints f) (ints t) (int axis)
           (int parts) (int i))),
       mk "split_landing_keeps_device" (args ++ [toString i])
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.split_landing_keeps_device (ints f) (ints t)
           (int axis) (int parts) (int i)))]
  return out

/-- The reshapes of ml's `shape_rules_test.agc` that keep a split (the heads of
a projection, a GQA fold, a merge, the rows of a cache write) and the ones that
do not, a split whose length does not split evenly (`[2, 3, 2]` to `[2, 6]`,
where a landing would move elements), and inputs the guards refuse: no parts,
an axis outside, an empty or a negative axis, a volume past `Int.MAX`. -/
def splitCases : List Case := Id.run do
  let mut out : List Case := []
  let reshapes : List (List Int × List Int × Int × Int) :=
    [([1, 4096], [1, 1, 32, 128], 1, 2), ([2, 1, 32, 128], [2, 1, 4096], 2, 2),
     ([1, 32, 1, 128], [1, 8, 4, 128], 1, 2), ([2, 32, 3, 8], [2, 8, 12, 8], 1, 4),
     ([8, 1, 8, 16], [8, 128], 2, 2), ([6, 64], [6, 1, 8, 8], 1, 2), ([4, 6], [24], 1, 2),
     ([2, 6], [2, 2, 3], 1, 2), ([2, 6], [2, 3, 2], 1, 2), ([2, 6], [12], 1, 2), ([2, 3], [2, 3], 1, 2),
     ([2, 4], [2, 4], 2, 2), ([2, 3, 2], [2, 6], 1, 2), ([2, 4, 3], [2, 2, 6], 1, 2),
     ([2, 4, 3], [2, 12], 1, 4), ([3, 4], [12], 0, 3), ([3, 4], [3, 1, 4], 1, 4),
     ([3, 4], [3, 4], 1, 0), ([3, 4], [3, 4], -1, 2), ([3, 4], [3, 4], intMin, 1),
     ([3, 4], [3, 4], 1, intMax), ([3, 4], [3, 4], 1, -2), ([2, 0], [0], 1, 1), ([2, -2], [-4], 0, 2),
     ([intMax, 2], [2, intMax], 1, 2), ([2, 2], [4, 1], 0, 2), ([4], [2, 2], 0, 2), ([], [], 0, 1)]
  for (f, t, axis, parts) in reshapes do
    let n := f.foldl (· * ·) 1
    out := out ++ splitCase f t axis parts
      (([-1, 0, 1, 2, 3, 5, n / 2, n - 1, n, intMax].filter (· ≤ intMax)).eraseDups)
  return out

/-- Random reshapes from `seed`: the same factors grouped in two ways, so most
of them keep some split, an axis and a part count around the valid ones, and
an element of the tensor or one past it. -/
def splitRandomCases (seed : UInt64) (count : Nat) : List Case := Id.run do
  let mut out : List Case := []
  let mut s := seed
  for _ in [0:count] do
    let (n, s1) := randomIn s 1 6
    s := s1
    let mut factors : List Int := []
    for _ in [0:n.toNat] do
      let (x, s2) := randomIn s 1 4
      factors := factors ++ [x]
      s := s2
    let mut f : List Int := []
    let mut t : List Int := []
    for x in factors do
      let (a, s3) := next s
      let (b, s4) := next s3
      s := s4
      f := if a % 2 == 0 && !f.isEmpty then f.dropLast ++ [f.getLast! * x] else f ++ [x]
      t := if b % 2 == 0 && !t.isEmpty then t.dropLast ++ [t.getLast! * x] else t ++ [x]
    let (axis, s5) := randomIn s (-1) (f.length + 2)
    let (parts, s6) := randomIn s5 0 5
    let total := factors.foldl (· * ·) 1
    let (i, s7) := randomIn s6 (-1) (total.toNat + 2)
    let (j, s8) := randomIn s7 0 total.toNat
    s := s8
    out := out ++ splitCase f t axis parts [i, j]
  return out

/-- The qwen4exp GGUF layout rules: small head counts (the model lists the
range), every invalid input, and shapes one off. -/
def qwenCases : List Case := Id.run do
  let mut out : List Case := []
  for k in [-1, 0, 1, 2, 3, 4, 16] do
    for v in [-1, 0, 1, 2, 3, 4, 6, 8, 12, 32] do
      out := out ++
        [mk "v_head_order" [toString k, toString v] (showListM (v_head_order (int k) (int v))),
         mk "v_head_inverse" [toString k, toString v]
           (showListM (v_head_inverse (int k) (int v)))]
  let configs : List (Int × Int × Int × Int × Int) :=
    [(8, 2, 4, 4, 3), (5, 1, 1, 1, 1), (8, 2, 4, 3, 3), (0, 2, 4, 4, 3), (8, 0, 4, 4, 3),
      (8, 2, 0, 4, 3), (8, 2, 4, 0, 3), (8, 2, 4, 4, 0), (8, -1, 4, 4, 3), (16, 4, 2, 8, 5)]
  for (hidden, k, kd, v, vd) in configs do
    let qkv := 2 * k * kd + v * vd
    let gate := v * vd
    for rows in [qkv + gate, qkv + gate + 1, qkv + gate - 1, qkv, 0] do
      for shape in [[rows, hidden], [rows, hidden + 1], [rows], [rows, hidden, 1]] do
        out := out ++ [mk "attn_qkv_gate_splits"
          [showInts shape, toString hidden, toString k, toString kd, toString v, toString vd]
          (showListM (attn_qkv_gate_splits (ints shape) (int hidden) (int k) (int kd) (int v)
            (int vd)))]
    for rows in [2 * k * kd + v * vd, 2 * k * kd + v * vd + 1, 2 * k * kd] do
      for shape in [[rows, hidden], [rows, 0], [rows]] do
        out := out ++ [mk "ssm_qkv_splits"
          [showInts shape, toString k, toString kd, toString v, toString vd]
          (showListM (ssm_qkv_splits (ints shape) (int k) (int kd) (int v) (int vd)))]
    for rows in [2 * v, 2 * v + 1, v] do
      for shape in [[rows, hidden], [rows, hidden - 1], [rows]] do
        out := out ++ [mk "ssm_beta_alpha_splits" [showInts shape, toString hidden, toString v]
          (showListM (ssm_beta_alpha_splits (ints shape) (int hidden) (int v)))]
  let hcs : List (Int × Int × Int) :=
    [(8, 4, 2), (8, 4, 4), (8, 4, 1), (0, 4, 2), (8, 0, 2), (3, 1, 3)]
  for (hidden, lowrank, streams) in hcs do
    for rows in [lowrank + streams, lowrank + streams + 1, lowrank] do
      for shape in [[rows, streams * hidden], [rows, hidden], [rows]] do
        out := out ++ [mk "hc_down_inject_splits"
          [showInts shape, toString hidden, toString lowrank, toString streams]
          (showListM (hc_down_inject_splits (ints shape) (int hidden) (int lowrank)
            (int streams)))]
  -- Parts that overflow an Int: ml raises RUNTIME-INTEGER-OVERFLOW, not [].
  let big : Int := 4611686018427387904
  out := out ++
    [mk "attn_qkv_gate_splits" [showInts [1, 8], "8", toString big, "1", toString big, "1"]
      (showListM (attn_qkv_gate_splits (ints [1, 8]) (int 8) (int big) (int 1) (int big) (int 1))),
     mk "attn_qkv_gate_splits" [showInts [1, 8], "8", "1", "1", toString big, "2"]
      (showListM (attn_qkv_gate_splits (ints [1, 8]) (int 8) (int 1) (int 1) (int big) (int 2))),
     mk "ssm_qkv_splits" [showInts [1, 8], toString big, "1", toString big, "1"]
      (showListM (ssm_qkv_splits (ints [1, 8]) (int big) (int 1) (int big) (int 1))),
     mk "ssm_beta_alpha_splits" [showInts [1, 8], "8", toString big]
      (showListM (ssm_beta_alpha_splits (ints [1, 8]) (int 8) (int big))),
     mk "hc_down_inject_splits" [showInts [3, 8], toString intMax, "1", "2"]
      (showListM (hc_down_inject_splits (ints [3, 8]) (int intMax) (int 1) (int 2))),
     mk "hc_down_inject_splits" [showInts [1, 8], "8", toString intMax, "2"]
      (showListM (hc_down_inject_splits (ints [1, 8]) (int 8) (int intMax) (int 2)))]
  out := out ++ [mk "splits_cover?" [showInts [], toString intMin]
    (showBoolM (splits_cover? (ints []) (int intMin)))]
  let splits : List (List Int) := [[], [0], [0, 4], [0, 4, 4, 2], [0, 4, 5, 2], [0, 4, 3, 2],
    [1, 4], [0, 0, 0, 4], [0, -1, -1, 5], [0, 4, 4], [0, intMax, intMax, 1], [0, 2, 2, 2, 4, 2]]
  for sp in splits do
    for total in [0, 4, 6, 7, -1] do
      out := out ++ [mk "splits_cover?" [showInts sp, toString total]
        (showBoolM (splits_cover? (ints sp) (int total)))]
  return out

/-- The tiled key heads and the PLE addressing of ml#583: every check, the
overflow edges of the sums and products, and heads that leave the table. -/
def pleCases : List Case := Id.run do
  let mut out : List Case := []
  for j in [-1, 0, 1, 5, 7, intMax, intMin] do
    for k in [-1, 0, 1, 2, 3, intMax] do
      out := out ++ [mk "tiled_key_head" [toString j, toString k] (showM (tiled_key_head (int j) (int k)))]
      out := out ++
        [mk "tiled_key_head_valid" [toString j, toString k]
          (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.tiled_key_head_valid (int j) (int k))),
         mk "tiled_key_head_in_range" [toString j, toString k]
           (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.tiled_key_head_in_range (int j) (int k)))]
  for k in [-1, 0, 1, 2, 3, 4] do
    for v in [-1, 0, 1, 2, 4, 6, 8, 12] do
      out := out ++ [mk "tiled_key_heads" [toString k, toString v] (showListM (tiled_key_heads (int k) (int v)))]
  for a in [-1, 0, 5, intMax - 5, intMax, intMin] do
    for b in [-1, 0, 5, 6, intMax, intMin] do
      out := out ++ [mk "ple_table_offset" [toString a, toString b] (showM (ple_table_offset (int a) (int b)))]
  for w in [-1, 0, 1, 32, 33, 256] do
    for bv in [-1, 0, 1, 32] do
      for bb in [0, 1, 34, intMax] do
        out := out ++ [mk "ple_row_bytes" [toString w, toString bv, toString bb]
          (showM (ple_row_bytes (int w) (int bv) (int bb)))]
  for t in [-1, 0, 100, intMax] do
    for rb in [0, 1, 34, intMax] do
      for id in [-1, 0, 3, intMax] do
        out := out ++ [mk "ple_row_offset" [toString t, toString rb, toString id]
          (showM (ple_row_offset (int t) (int rb) (int id)))]
  let heads : List (List Int × List Int) := [([], []), ([0], [4]), ([0, 4], [4, 4]), ([0, 4], [4, 5]),
    ([0, 4], [0, 4]), ([0, -1], [4, 4]), ([0, 4], [4]), ([intMax], [1]), ([0, intMax], [9, 1]),
    ([1, 2, 3], [7, 6, 5]), ([0, 0, 0], [8, 8, 8]), ([0], [intMin]),
    ([4], [intMax]), ([0, 7], [8, intMax]), ([intMax - 1], [1]), ([intMax - 1], [2])]
  for (o, z) in heads do
    for rows in [-1, 0, 4, 8, 9, intMax] do
      out := out ++ [mk "ple_bad_head" [showInts o, showInts z, toString rows]
        (showM (ple_bad_head (ints o) (ints z) (int rows)))]
  for m in [-1, 0, 7, intMax] do
    for z in [-1, 0, 1, 5] do
      for o in [-1, 0, 3, intMax] do
        out := out ++ [mk "ple_row_id" [toString m, toString z, toString o]
          (showM (ple_row_id (int m) (int z) (int o)))]
  for (w, bv, bb) in [(intMax, 1, 1), (intMax - 1, 2, 3)] do
    out := out ++ [mk "ple_row_bytes" [toString w, toString bv, toString bb]
      (showM (ple_row_bytes (int w) (int bv) (int bb)))]
  for (t, rb, id) in [(intMax - 88, 88, 1), (intMax - 87, 88, 1)] do
    out := out ++ [mk "ple_row_offset" [toString t, toString rb, toString id]
      (showM (ple_row_offset (int t) (int rb) (int id)))]
  for o in [intMax - 5, intMax - 4] do
    out := out ++ [mk "ple_row_id" ["5", "10", toString o]
      (showM (ple_row_id (int 5) (int 10) (int o)))]
  for ids in [[], [0], [0, 7], [-1], [8], [3, 8], [intMin], [intMax]] do
    for rows in [-1, 0, 1, 8, 9] do
      out := out ++ [mk "ple_row_ids_valid?" [showInts ids, toString rows]
        (showBoolM (ple_row_ids_valid? (ints ids) (int rows)))]
  return out

/-- The slot cache rules: small capacities (the model lists the range), and
the edges of the arithmetic of `slot_range`. -/
def slotCases : List Case := Id.run do
  let mut out : List Case := []
  let useds : List (List Int) := [[], [0], [1], [0, 1], [2, 0, 1], [0, 1, 2, 3], [3, 1], [-1, 5], [0, 0, 2]]
  for used in useds do
    for cap in [-1, 0, 1, 2, 3, 4, 5] do
      out := out ++ [mk "free_slot" [showInts used, toString cap] (showM (free_slot (ints used) (int cap))),
        mk "slots_valid" [showInts used, toString cap] (showBoolM (slots_valid (ints used) (int cap)))]
  for highest in [-2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 16, intMax] do
    for cap in [-1, 0, 1, 2, 3, 4, 6, 8, 16, 17] do
      out := out ++ [mk "slot_width" [toString highest, toString cap]
        (showM (slot_width (int highest) (int cap)))]
  for r in [-1, 0, 1, 3, intMax, intMin] do
    out := out ++ [mk "slot_of_row" [toString r] (showM (slot_of_row (int r))),
      mk "slot_prefill_start" [toString r] (showListM (slot_prefill_start (int r)))]
    for p in [0, 5, -1] do
      out := out ++ [mk "slot_write_index" [toString r, toString p]
        (showListM (slot_write_index (int r) (int p)))]
  out := out ++ [mk "slot_write_axes" [] (showListM slot_write_axes)]
  let big : Int := 3037000500
  -- [2, 1, 1, 2^62]: slot 1 starts at 2^62, and its end 2^63 overflows.
  let shapes : List (List Int) := [[4, 2, 8, 16], [1, 1, 1, 1], [3, 0, 5, 2], [2, 3], [], [4, 2, big, big],
    [2, big, 1, big], [2, 1, 1, 4611686018427387904]]
  for shape in shapes do
    for slot in [0, 1, 3, -1, intMax] do
      out := out ++ [mk "slot_range" [showInts shape, toString slot]
        (showListM (slot_range (ints shape) (int slot)))]
  return out

/-- The matrix `[r, c]` of `shape` with the row-major `values`. -/
def mat (shape values : List Int) : Model.Mat Int :=
  let c := (shape.getD 1 0).toNat
  ⟨(shape.getD 0 0).toNat, c, fun i j => values.getD (i * c + j) 0⟩

/-- `Model.dot` of `x : [m, k]` by `w` on `axis` (`[k, n]` on axis 0, `[n, k]`
on axis 1), with the values `xv` and `wv`. Its result is the shape, then the
values in row-major order. On agentica it is ml's `Reference.matmul`, which
computes in floats: with values in `-9..9` and `k ≤ 4` every sum is at most
324, exact in a float. -/
def dotCase (m k n axis : Nat) (xv wv : List Int) : Case :=
  let ws : List Int := if axis = 0 then [k, n] else [n, k]
  let d := Model.dot (mat [m, k] xv) (mat ws wv) axis
  let vals := (List.range d.rows).flatMap fun i => (List.range d.cols).map (d.get i)
  mk "dot" [showInts [m, k], showInts xv, showInts ws, showInts wv, toString axis]
    s!"list {showInts ([(d.rows : Int), d.cols] ++ vals)}"

/-- The values `1, 2, ...` with every third negative, `count` of them. -/
def counting (count : Nat) (start : Int) : List Int :=
  (List.range count).map fun (i : Nat) => if i % 3 == 2 then -(start + i) else start + i

/-- The functions of ml's `ShapeRules` (`Agentica/Ml/Tensor/ShapeRules.lean`).
The ranks and the ranges stay small: the Lean model lists every value of a
range. -/
def cases : List Case := Id.run do
  let mut out : List Case := []
  for a in [-8, -1, 0, 1, 2, 3, 7, 8, intMin, intMax] do
    for b in [-2, -1, 0, 1, 2, 4] do
      out := out ++
        [mk "gqa_group" [toString a, toString b] (showM (gqa_group (int a) (int b))),
         mk "gqa_kv_head" [toString a, toString b] (showM (gqa_kv_head (int a) (int b)))]
  for h in [0, 1, 5, 7, -1] do
    for i in [0, 2] do
      for g in [0, 1, 2, 4] do
        for seq in [1, 3, intMax] do
          out := out ++ [mk "folded_index" [toString h, toString i, toString g, toString seq]
              (showListM (folded_index (int h) (int i) (int g) (int seq)))]
  -- Every index of each shape, then indices too short, outside the shape or
  -- whose offset overflows.
  let shapes : List (List Int) := [[], [3], [2, 3], [2, 3, 4], [1, 4, 2, 3]]
  for s in shapes do
    let boxes := s.foldr (fun n acc => (List.range n.toNat).flatMap fun (k : Nat) => acc.map ((k : Int) :: ·)) [[]]
    for ix in boxes do
      out := out ++ [mk "offset" [showInts s, showInts ix] (showM (offset (ints s) (ints ix)))]
  let big : Int := 4294967296
  for (s, ix) in ([([2, 3], [0]), ([2, 3], [0, 5]), ([3], []), ([big, big, big], [1, 0, 0]),
      ([2, 3], [-1, 0])] : List (List Int × List Int)) do
    out := out ++ [mk "offset" [showInts s, showInts ix] (showM (offset (ints s) (ints ix)))]
  -- The law over `offset` and its precondition: indices on and outside the
  -- box, and volumes past the overflow edge (2^62 * 2, intMax * 2).
  let lawShapes : List (List Int) := [[], [1], [3], [2, 3], [1, 1], [0], [2, 0], [0, 3], [-1],
    [2, -3], [intMax], [intMax, 2], [2, intMax], [4611686018427387904, 2], [intMin, -1]]
  for s in lawShapes do
    out := out ++ [mk "offset_volume" [showInts s]
      (showM (Agentica.Ml.Tensor.ShapeRules.Laws.offset_volume (ints s)))] ++ volumeCases s
    for ix in [[], [0], [1], [0, 0], [1, 2], [2, 3], [-1, 0], [0, -1], [0, 0, 0], [intMax],
        [intMax, intMax], [-1]] do
      out := out ++
        [mk "offset_valid" [showInts s, showInts ix]
          (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.offset_valid (ints s) (ints ix))),
         mk "offset_in_range" [showInts s, showInts ix]
           (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.offset_in_range (ints s) (ints ix)))]
  for s in volumeEdgeShapes do
    out := out ++ volumeCases s
  let qs : List (List Int) := [[1, 8, 4, 16], [2, 6, 3, 5], [1, 4, 2, 8], [3, 12, 2, 7], [1, 2], [], [2, 6, 3],
    [1, 8, intMax, 2], [intMin, -1, 2, 3]]
  for q in qs do
    for kv in [1, 2, 4, 0, 3, -1] do
      out := out ++ [mk "gqa_folded_query" [showInts q, toString kv]
          (showListM (gqa_folded_query (ints q) (int kv)))]
      for n in [5, 7] do
        out := out ++
          [mk "gqa_scores_shape" [showInts q, toString kv, toString n]
              (showListM (gqa_scores_shape (ints q) (int kv) (int n))),
           mk "gqa_context_shape" [showInts q, toString kv, toString n]
               (showListM (gqa_context_shape (ints q) (int kv) (int n)))]
    for keys in [5, 7, 0, -1, intMax] do
      out := out ++ [mk "gqa_full_scores" [showInts q, toString keys]
          (showListM (gqa_full_scores (ints q) (int keys)))]
  out := out ++ [mk "gqa_batch_dims" [] (showListM gqa_batch_dims),
    mk "matmul_lhs_contract" [] (showM matmul_lhs_contract)]
  for b in [true, false] do
    out := out ++ [mk "matmul_rhs_contract" [toString b] (showM (matmul_rhs_contract b))]
  for lhs in [[2, 3], [], [7, 1, 9]] do
    for rhs in [[3, 4], [4, 3], [5], []] do
      for axis in [0, 1, 2, -1, intMin] do
        out := out ++ [mk "matmul_shape" [showInts lhs, showInts rhs, toString axis]
            (showListM (matmul_shape (ints lhs) (ints rhs) (int axis)))]
  let ranks := (List.range 44).map (fun (k : Nat) => (k : Int) - 3) ++ [intMin, intMin + 1]
  for rank in ranks do
    out := out ++ [mk "batch_matmul_batch" [toString rank]
        (showListM (batch_matmul_batch (int rank)))]
  for rank in ranks ++ [intMax] do
    out := out ++ [mk "batch_matmul_contract" [toString rank]
        (showListM (batch_matmul_contract (int rank)))]
  for a in [-2, -1, 0, 1, 2, 3, 4] do
    for b in [0, 1, 2, 4, 6, intMin] do
      out := out ++ [mk "broadcast_dims" [toString a, toString b]
          (showListM (broadcast_dims (int a) (int b)))]
  for a in [[], [1], [3], [1, 3], [2, 3], [4, 1], [5, 1, 7], [1, 2, 3]] do
    for b in [[3], [2, 3], [4, 3], [4, 1, 3], [5, 6, 7], []] do
      out := out ++ [mk "broadcast_mismatch" [showInts a, showInts b]
          (showM (broadcast_mismatch (ints a) (ints b)))]
  out := out ++ slotCases ++ qwenCases ++ pleCases
  for (m, k, n) in [(2, 3, 2), (1, 1, 1), (3, 2, 4), (0, 2, 3), (2, 0, 3), (3, 2, 0)] do
    for axis in [0, 1] do
      out := out ++ [dotCase m k n axis (counting (m * k) 1) (counting (k * n) 7)]
  return out

/-- Random cases from `seed`, `count` per function: small shapes with an
index that is sometimes outside them, and small heads, groups and lists. -/
def randomCases (seed : UInt64) (count : Nat) : List Case := Id.run do
  let mut out : List Case := []
  let mut s := seed
  for _ in [0:count] do
    let (rank, s1) := randomIn s 0 5
    let mut shape : List Int := []
    let mut index : List Int := []
    let mut t := s1
    for _ in [0:rank.toNat] do
      let (d, t1) := randomIn t 1 5
      let (k, t2) := randomIn t1 (-1) (d.toNat + 2)
      shape := shape ++ [d]
      index := index ++ [k]
      t := t2
    let (h, s2) := randomIn t (-1) 17
    let (i, s3) := randomIn s2 0 8
    let (g, s4) := randomIn s3 0 5
    let (seq, s5) := randomIn s4 1 8
    let (heads, s6) := randomIn s5 (-2) 34
    let (kv, s7) := randomIn s6 (-1) 9
    let (q, s8) := randomInts s7
    let (to, s9) := randomInts s8
    let (cap, s10) := randomIn s9 (-1) 10
    let (r, s11) := randomInt s10
    let (m, s12) := randomIn s11 1 4
    let (k, s13) := randomIn s12 1 4
    let (n, s14) := randomIn s13 1 4
    let (axis, s15) := randomIn s14 0 2
    let (vk, s16) := randomIn s15 (-1) 6
    let (vv, s17) := randomIn s16 (-1) 18
    let mut xv : List Int := []
    let mut wv : List Int := []
    t := s17
    for _ in [0:(m * k).toNat] do
      let (v, t1) := randomIn t (-9) 19
      xv := xv ++ [v]
      t := t1
    for _ in [0:(k * n).toNat] do
      let (v, t1) := randomIn t (-9) 19
      wv := wv ++ [v]
      t := t1
    s := t
    -- A window and its shapes, from a seed that does not move `s`.
    let (wl, w1) := randomIn (s + 7) (-1) 12
    let (wk, w2) := randomIn w1 (-1) 7
    let (ws, w3) := randomIn w2 0 5
    let (wp, w4) := randomIn w3 (-1) 5
    let (woc, _) := randomIn w4 0 5
    let wshape := if shape.length < 5 then shape else shape.take 4
    -- Heads laid end to end (a size 0 now and then), in a table a few rows
    -- short or long, so that some cases pass every check.
    let pleSizes := q.map (· % 4)
    let pleOffsets := (pleSizes.foldl (fun (acc : List Int × Int) z => (acc.1 ++ [acc.2], acc.2 + z)) ([], 0)).1
    let pleRows := pleSizes.foldl (· + ·) 0 + cap - 2
    out := out ++ windowArith wl wk ws wp ++ windowShapes wshape woc wk ws wp ++
      [mk "offset" [showInts shape, showInts index] (showM (offset (ints shape) (ints index))),
       mk "offset_volume" [showInts shape]
         (showM (Agentica.Ml.Tensor.ShapeRules.Laws.offset_volume (ints shape))),
       mk "volume" [showInts shape] (showResult (Agentica.Ml.Tensor.Shapes.volume (ints shape))),
       mk "volume_fits" [showInts shape]
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.volume_fits (ints shape))),
       mk "volume_exact" [showInts shape]
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.volume_exact (ints shape))),
       mk "offset_valid" [showInts shape, showInts index]
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.offset_valid (ints shape) (ints index))),
       mk "offset_in_range" [showInts shape, showInts index]
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.offset_in_range (ints shape) (ints index))),
       mk "folded_index" [toString h, toString i, toString g, toString seq]
         (showListM (folded_index (int h) (int i) (int g) (int seq))),
       mk "gqa_group" [toString heads, toString kv] (showM (gqa_group (int heads) (int kv))),
       mk "gqa_kv_head" [toString h, toString g] (showM (gqa_kv_head (int h) (int g))),
       mk "gqa_folded_query" [showInts q, toString kv]
         (showListM (gqa_folded_query (ints q) (int kv))),
       mk "broadcast_mismatch" [showInts q, showInts to]
         (showM (broadcast_mismatch (ints q) (ints to))),
       mk "free_slot" [showInts (q.map (· % 8)), toString cap]
         (showM (free_slot (ints (q.map (· % 8))) (int cap))),
       mk "slots_valid" [showInts (q.map (· % 8)), toString cap]
         (showBoolM (slots_valid (ints (q.map (· % 8))) (int cap))),
       mk "slot_width" [toString h, toString cap] (showM (slot_width (int h) (int cap))),
       mk "slot_of_row" [toString r] (showM (slot_of_row (int r))),
       mk "slot_write_index" [toString r, toString h]
         (showListM (slot_write_index (int r) (int h))),
       mk "slot_prefill_start" [toString r] (showListM (slot_prefill_start (int r))),
       mk "slot_range" [showInts to, toString h] (showListM (slot_range (ints to) (int h))),
       dotCase m.toNat k.toNat n.toNat axis.toNat xv wv,
       mk "v_head_order" [toString vk, toString vv] (showListM (v_head_order (int vk) (int vv))),
       mk "v_head_inverse" [toString vk, toString vv]
         (showListM (v_head_inverse (int vk) (int vv))),
       mk "attn_qkv_gate_splits"
         [showInts [2 * m * k + vv * n + vv * n, axis + 1], toString (axis + 1), toString m,
           toString k, toString vv, toString n]
         (showListM (attn_qkv_gate_splits (ints [2 * m * k + vv * n + vv * n, axis + 1])
           (int (axis + 1)) (int m) (int k) (int vv) (int n))),
       mk "ssm_qkv_splits"
         [showInts [2 * vk * k + vv * n, m], toString vk, toString k, toString vv, toString n]
         (showListM (ssm_qkv_splits (ints [2 * vk * k + vv * n, m]) (int vk) (int k) (int vv)
           (int n))),
       mk "ssm_beta_alpha_splits" [showInts [2 * vv, m], toString m, toString vv]
         (showListM (ssm_beta_alpha_splits (ints [2 * vv, m]) (int m) (int vv))),
       mk "hc_down_inject_splits" [showInts [k + vk, vk * m], toString m, toString k, toString vk]
         (showListM (hc_down_inject_splits (ints [k + vk, vk * m]) (int m) (int k) (int vk))),
       mk "splits_cover?" [showInts q, toString vv] (showBoolM (splits_cover? (ints q) (int vv))),
       mk "tiled_key_head" [toString h, toString vk] (showM (tiled_key_head (int h) (int vk))),
       mk "tiled_key_head_valid" [toString h, toString vk]
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.tiled_key_head_valid (int h) (int vk))),
       mk "tiled_key_head_in_range" [toString h, toString vk]
         (showBoolM (Agentica.Ml.Tensor.ShapeRules.Laws.tiled_key_head_in_range (int h) (int vk))),
       mk "tiled_key_heads" [toString vk, toString vv] (showListM (tiled_key_heads (int vk) (int vv))),
       mk "ple_table_offset" [toString r, toString h] (showM (ple_table_offset (int r) (int h))),
       mk "ple_row_bytes" [toString (vv * n), toString n, toString r]
         (showM (ple_row_bytes (int (vv * n)) (int n) (int r))),
       mk "ple_row_offset" [toString h, toString (m + k), toString r]
         (showM (ple_row_offset (int h) (int (m + k)) (int r))),
       mk "ple_bad_head" [showInts q, showInts to, toString cap]
         (showM (ple_bad_head (ints q) (ints to) (int cap))),
       mk "ple_bad_head" [showInts pleOffsets, showInts pleSizes, toString pleRows]
         (showM (ple_bad_head (ints pleOffsets) (ints pleSizes) (int pleRows))),
       mk "ple_row_ids_valid?" [showInts (q.map (· % 10)), toString cap]
         (showBoolM (ple_row_ids_valid? (ints (q.map (· % 10))) (int cap))),
       mk "ple_row_id" [toString r, toString vv, toString h] (showM (ple_row_id (int r) (int vv) (int h))),
       mk "ple_row_ids_valid?" [showInts q, toString vv] (showBoolM (ple_row_ids_valid? (ints q) (int vv)))]
  return out

end Shape

def showOptionM (r : M (Option AInt)) : String :=
  match r with
  | .ok (some v) => s!"some {showInt v}"
  | .ok none => "none"
  | .error e => s!"halt {e.code}"

/-- The struct, enum and `Optional` functions of `samples/records.agc`, as
`translator/` writes them (`Agentica/Samples/Records.lean`). -/
def recordCases (a b c : Int) : List Case :=
  let (x, y, z) := (AInt.ofInt a, AInt.ofInt b, AInt.ofInt c)
  [{ fn := "capped", args := [toString a, toString b, toString c],
     expected := showOptionM (Samples.Records.capped x y z) },
   { fn := "capped_or", args := [toString a, toString b, toString c],
     expected := showM (Samples.Records.capped_or x y z) },
   { fn := "normalize_twice", args := [toString a, toString b],
     expected := showBoolM (Samples.Records.normalize_twice x y) },
   { fn := "build_order", args := [toString a, toString b],
     expected := showM (Samples.Records.build_order x y) }]

/-- The fixed cases: the edges of every function. -/
def fixedCases : List Case := Id.run do
  let mut out : List Case := []
  -- Products on both sides of the overflow edge: 3037000499² fits, 3037000500²
  -- does not, and -2^32 * 2^31 is MIN.
  for a in [2147483648, -2147483648, 3037000499, 3037000500, -3037000500, 4294967296, -4294967296] do
    for b in [2147483648, -2147483648, 3037000499, 3037000500, -3037000500] do
      out := out ++ [intCases "mul" AInt.mul a b]
  for a in edges do
    for b in edges do
      out := out ++ recordCases a b a
      for (fn, f) in [("add", AInt.add), ("sub", AInt.sub)] ++ mulDiv do
        out := out ++ [intCases fn f a b]
      for (fn, f) in binaryPure do
        out := out ++ [pureCases fn f a b]
      for (fn, f) in compares do
        out := out ++ [compareCase fn f a b]
    out := out ++ unaryCases a
    out := out ++ sizedCases a
    for b in edges do
      out := out ++ uint64Cases a b 8
  for a in shifted do
    for n in counts do
      out := out ++ uint64Cases a a n
    for n in counts do
      for (fn, f) in binaryInt.drop 2 do
        out := out ++ [intCases fn f a n]
  let sample : List UInt8 := [1, 2, 255]
  for i in [-1, 0, 1, 2, 3, intMax, intMin] do
    out := out ++ bytesCases sample i
  -- Ten bytes, with the sign bit set at several places, so every reader has
  -- in-range offsets, negative values and a u64 above Int.MAX.
  let long : List UInt8 := [1, 2, 255, 128, 0, 127, 254, 129, 200, 3]
  for i in [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    out := out ++ bytesCases long i
  out := out ++ bytesCases [] 0
  -- The sign edges of each reader, at offset 0.
  for b in [[0, 0, 0, 0, 0, 0, 0, 127], [0, 0, 0, 0, 0, 0, 0, 128], [255, 127], [0, 128],
      [255, 255, 255, 127], [0, 0, 0, 128], List.replicate 8 255, [127], [128],
      [127, 255], [128, 0], [127, 255, 255, 255], [128, 0, 0, 0], [127, 0, 0, 0, 0, 0, 0, 0],
      [128, 0, 0, 0, 0, 0, 0, 0]] do
    out := out ++ bytesCases b 0
  -- Lists of Ints: empty, the byte edges, an item outside at each place.
  for xs in [[], [0], [255], [256], [-1], [0, 255], [1, 2, 3], [1, 256, -1], [1, 2, -1],
      [intMax], [intMin], [255, 255, 255, 255, 255, 255, 255, 255], [0, 0, 300]] do
    out := out ++ listCases xs
  -- Each range edge of the writers, and one past it.
  for a in [0, -1, 127, 128, -128, -129, 255, 256, 32767, 32768, -32768, -32769, 65535, 65536,
      2147483647, 2147483648, -2147483648, -2147483649, 4294967295, 4294967296, intMax, intMin,
      258, -258, 16909060, 72623859790382856] do
    out := out ++ writerCases a ++ sizedCases a
  for a in [-3, -1, 0, 1, 2, 5, 17] do
    for b in [-3, -1, 0, 1, 2, 5, 17, 40] do
      out := out ++ loopCases a b
  -- The law of `samples/loops.agc` at both ends of `Int` and around them, so
  -- the run sees that a range at the extremes is empty too.
  out := out ++ edges.map fun a =>
    { fn := "sum_empty_range", args := [toString a],
      expected := showBoolM (Samples.Loops.sum_empty_range (AInt.ofInt a)) }
  -- The precondition and the law under it at the ends of `Int` and around
  -- them: the precondition is false at the extremes, and the law halts at 0.
  -- Every input where the precondition holds (1, 2, 5, 10) and some near
  -- them, so scripts/lawtest.py sees the law at each one.
  let divisorEdges := edges ++ [5, 10, -5, -10, 20]
  out := out ++ divisorEdges.map fun a =>
    { fn := "small_divisor", args := [toString a],
      expected := showBoolM (Samples.Loops.small_divisor (AInt.ofInt a)) }
  out := out ++ divisorEdges.map fun a =>
    { fn := "ten_div_mul", args := [toString a],
      expected := showBoolM (Samples.Loops.ten_div_mul (AInt.ofInt a)) }
  -- A sum that overflows on its last value, up and down.
  out := out ++ [(intMax - 2, intMax), (intMin, intMin + 3)].map fun (a, b) =>
    { fn := "sum_range", args := [toString a, toString b],
      expected := showM (Samples.Loops.sum_range (AInt.ofInt a) (AInt.ofInt b)) }
  -- An inclusive range that ends at the top or starts at the bottom of Int.
  out := out ++ [(intMax - 2, intMax), (intMin, intMin + 2), (intMax, intMax)].map fun (a, b) =>
    { fn := "count_inclusive", args := [toString a, toString b],
      expected := showM (Samples.Loops.count_inclusive (AInt.ofInt a) (AInt.ofInt b)) }
  -- A grow whose `n` overflows in the loop.
  let growEnd := showM (Samples.Loops.grow (AInt.ofInt 3) (AInt.ofInt intMax))
  out := out ++ [{ fn := "grow", args := ["3", toString intMax], expected := growEnd }]
  -- A walk that overflows on its last step.
  let walkEnd := showResult (Samples.Loops.walk (AInt.ofInt (intMax - 2)) (AInt.ofInt 2))
  out := out ++ [{ fn := "walk", args := [toString (intMax - 2), "2"], expected := walkEnd }]
  for b in [[], [1], [1, 2, 255], List.replicate 300 7] do
    out := out ++ [frameCase b]
  for a in [[], [1], [1, 2, 255]] do
    for b in [[], [0], [128, 255]] do
      out := out ++ [plusCase a b]
  -- Lists of Ints: indices around both ends and the extremes; values inside,
  -- outside and at the edges.
  let lists : List (List Int) :=
    [[], [0], [1, 2, -3], [intMax, intMin, 0, -1], [5, 5, 5], (List.range 40).map Int.ofNat,
     [intMax, 1], [3, 1, 3, 2, 1]]
  for xs in lists do
    for (i, v) in ([(-1, 0), (0, -3), (1, 5), (2, intMax), (3, intMin), (xs.length - 1, 39),
        (xs.length, 100), (intMax, -1), (intMin, 1)] : List (Int × Int)) do
      out := out ++ loopListCases xs i v
      for ys in [[], [7], [intMin, intMax]] do
        out := out ++ listIntCases xs i v ys
  return out

/-- Random cases from a fixed seed: `perFunction` for each function. -/
def randomCases (seed : UInt64) (perFunction : Nat) : List Case := Id.run do
  let mut s := seed
  let mut out : List Case := []
  for _ in [0:perFunction] do
    let (a, s1) := randomInt s
    let (b, s2) := randomInt s1
    let (n, s3) := randomIn s2 (-3) 72
    let (bytes, s4) := randomBytes s3
    let (i, s5) := randomIn s4 (-2) (bytes.length + 4)
    let (xs, s6) := randomInts s5
    let (more, s7) := randomBytes s6
    let (ys, s8) := randomInts s7
    let (k, s9) := randomIn s8 (-2) (xs.length + 4)
    let (pick, s10) := next s9
    s := s10
    -- The value is an item of the list half of the time, for include?.
    let v := if pick % 2 == 0 && !xs.isEmpty then xs[pick.toNat % xs.length]! else b
    out := out ++ listIntCases xs k v ys ++ loopListCases xs k v
    out := out ++ listCases xs ++ [plusCase bytes more, frameCase more] ++ writerCases a
    for (fn, f) in binaryInt do
      out := out ++ [intCases fn f a (if fn.startsWith "shift" then n else b)]
    -- A small divisor as often as a large one, so `/` and `%` see both.
    for (fn, f) in mulDiv do
      out := out ++ [intCases fn f a b, intCases fn f a n]
    for (fn, f) in binaryPure do
      out := out ++ [pureCases fn f a b]
    for (fn, f) in compares do
      out := out ++ [compareCase fn f a b]
    out := out ++ unaryCases a ++ bytesCases bytes i ++ sizedCases a ++ uint64Cases a b n
    let (p, s8) := randomIn s (-20) 80
    let (q, s9) := randomIn s8 (-20) 80
    s := s9
    out := out ++ loopCases p q ++ recordCases a b n
  return out

def main : IO Unit := do
  let cases := fixedCases ++ Shape.cases ++ Shape.windowCases ++ Shape.splitCases ++ randomCases 20261109 40 ++
    Shape.randomCases 20261203 40 ++ Shape.splitRandomCases 20261214 80
  let mut id := 0
  for c in cases do
    IO.println s!"{id}\t{c.fn}\t{" ".intercalate c.args}\t{c.expected}"
    id := id + 1
