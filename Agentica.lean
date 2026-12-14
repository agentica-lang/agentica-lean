-- The imports of every module under Agentica/ go here, at the top of the file:
-- an import below the module doc would not parse.
import Agentica.Ml.Tensor.ShapeRules
import Agentica.Ml.Tensor.ShapeRules.Laws
import Agentica.Ml.Tensor.ShapeRules.Proofs.BatchMatmul
import Agentica.Ml.Tensor.ShapeRules.Proofs.Broadcast
import Agentica.Ml.Tensor.ShapeRules.Proofs.Gqa
import Agentica.Ml.Tensor.ShapeRules.Proofs.Matmul
import Agentica.Ml.Tensor.ShapeRules.Proofs.Offset
import Agentica.Ml.Tensor.ShapeRules.Proofs.OffsetRange
import Agentica.Ml.Tensor.ShapeRules.Proofs.Slots
import Agentica.Ml.Tensor.ShapeRules.Proofs.VHeads
import Agentica.Ml.Tensor.ShapeRules.Proofs.Splits
import Agentica.Ml.Tensor.ShapeRules.Proofs.SplitLanding
import Agentica.Ml.Tensor.ShapeRules.Proofs.TiledHeads
import Agentica.Ml.Tensor.ShapeRules.Proofs.TiledKeyHeadRange
import Agentica.Ml.Tensor.ShapeRules.Proofs.Ple
import Agentica.Ml.Tensor.ShapeRules.Proofs.Steps
import Agentica.Ml.Tensor.ShapeRules.Proofs.Volume
import Agentica.Ml.Tensor.ShapeRules.Proofs.Window
import Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes
import Agentica.Ml.Tensor.Shapes
import Agentica.Ml.Tensor.Window
import Agentica.Model.BatchMatmul
import Agentica.Model.Broadcast
import Agentica.Model.Gqa
import Agentica.Model.Matmul
import Agentica.Model.Offset
import Agentica.Model.Ple
import Agentica.Model.SlotWrites
import Agentica.Model.Splits
import Agentica.Model.TiledHeads
import Agentica.Model.VHeads
import Agentica.Model.Slots
import Agentica.Model.ShortSearch
import Agentica.Model.ShortSearch.Trace
import Agentica.Prelude.Bytes
import Agentica.Prelude.Cutoff
import Agentica.Prelude.Bytes.FromList
import Agentica.Prelude.Bytes.Plus
import Agentica.Prelude.Int
import Agentica.Prelude.Int.Arith
import Agentica.Prelude.Int.Bits
import Agentica.Prelude.Int.Compare
import Agentica.Prelude.Int.Div
import Agentica.Prelude.Int.Mod
import Agentica.Prelude.Int.Mul
import Agentica.Prelude.Int.Neg
import Agentica.Prelude.Int.ShiftLeft
import Agentica.Prelude.Int.ShiftRight
import Agentica.Prelude.Int.ShiftRightUnsigned
import Agentica.Prelude.Int.Wrap
import Agentica.Prelude.List
import Agentica.Prelude.List.Append
import Agentica.Prelude.List.Include
import Agentica.Prelude.List.Plus
import Agentica.Prelude.List.Reverse
import Agentica.Prelude.List.Set
import Agentica.Prelude.Range
import Agentica.Prelude.Result
import Agentica.Prelude.Result.Unwrap
import Agentica.Prelude.RuntimeError
import Agentica.Prelude.Sized
import Agentica.Prelude.Sized.ToI
import Agentica.Prelude.String.FromInt
import Agentica.Prelude.UInt64.Bits
import Agentica.Prelude.UInt64.ShiftRight
import Agentica.Prelude.UInt64.ToI
import Agentica.Samples.Lists
import Agentica.Samples.Lists.Proofs.LengthOf
import Agentica.Samples.Lists.Proofs.MemberAgrees
import Agentica.Samples.Loops
import Agentica.Samples.Loops.Proofs.SumEmptyRange
import Agentica.Samples.Loops.Proofs.TenDivMul
import Agentica.Samples.Records
import Agentica.Samples.Records.Proofs.NormalizeTwice
import Agentica.Std.Binary
import Agentica.Std.Binary.Proofs.Frame
import Agentica.Std.Binary.Proofs.Read8
import Agentica.Std.Binary.Proofs.ReadFrameLength
import Agentica.Std.Binary.Proofs.ReadSigned
import Agentica.Std.Binary.Proofs.ReadSignedBe
import Agentica.Std.Binary.Proofs.ReadU16Be
import Agentica.Std.Binary.Proofs.ReadU16Le
import Agentica.Std.Binary.Proofs.ReadU32Be
import Agentica.Std.Binary.Proofs.ReadU32Le
import Agentica.Std.Binary.Proofs.ReadU64Be
import Agentica.Std.Binary.Proofs.ReadU64Le
import Agentica.Std.Binary.Proofs.RoundTrip
import Agentica.Std.Binary.Proofs.Write

/-!
# Agentica in Lean

The root of the `Agentica` library, which imports every module under
`Agentica/`: the prelude (`Agentica/Prelude/`, the model of the VM's types and
builtins), and later the translated code and its proofs.
-/
