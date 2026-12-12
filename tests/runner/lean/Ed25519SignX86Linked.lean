import Lean.Data.Json
import Proofs.Ed25519Sign.X86RootResources

/-! Exact x86-64 signing text and literals, including every nested child. -/
namespace Crypto.Ed25519.Sign.X86_64.LinkAudit

open Lean X86 Crypto.Ed25519
open Crypto.Reference (sha512InitialWord)
open Crypto.Reference.SHA512Block (roundConstant)
open EthLib.Base.ByteOrder (toLE)

private def anchor : Val := 4096

private structure Section where
  label : String
  offset : Int
  bytes : List Nat
  deriving ToJson

private def literal (label : String) (address : Val) (bs : Array UInt8) : Section :=
  ⟨label, (address - anchor).toInt, bs.toList.map UInt8.toNat⟩

private def code (label : String) (address : Val) (parcels : List (Array UInt8)) : Section :=
  literal label address (parcels.foldl Array.append #[])

private def word (n : Nat) : Array UInt8 := (toLE 8 n).toArray

private def shaSections (profile : LinkProfile) : List Section :=
  let sha := shaBase profile anchor
  [code "sha512" sha Crypto.SHA512CallerRebindImage.X86_64.entry,
   code "sha512_init" (sha + 80#64) Crypto.SHA512CallerRebindImage.X86_64.init,
   code "sha512_update" (sha + 176#64) Crypto.SHA512CallerRebindImage.X86_64.update,
   code "sha512_final" (sha + 496#64) Crypto.SHA512CallerRebindImage.X86_64.final,
   code "sha512_blocks" (sha + 784#64) Crypto.SHA512Blocks.Image.X86_64,
   literal "sha512_round_constants" (sha + 1920#64)
     ((List.finRange 80).toArray.flatMap fun i => word (roundConstant i).toNat),
   literal "sha512_initial_state" (sha + 2560#64)
     ((List.finRange 8).toArray.flatMap fun i => word (sha512InitialWord i).toNat)]

private def pointSections : List Section :=
  let mul := Multiply.address anchor
  let d := PointMul.X86_64.doubleBase mul
  let a := PointMul.X86_64.addBase mul
  let enc := Encode.address anchor
  [code "point_mul" mul PointMul.X86_64.pointMulImage,
   code "point_double" d PointDouble.X86_64.instructions,
   code "point_double_field_mul" (PointDouble.X86_64.childBase d .multiply) (PointDouble.X86_64.childBytes .multiply),
   code "point_double_field_add" (PointDouble.X86_64.childBase d .add) (PointDouble.X86_64.childBytes .add),
   code "point_double_field_sub" (PointDouble.X86_64.childBase d .sub) (PointDouble.X86_64.childBytes .sub),
   code "point_add" a PointAdd.X86_64.instructions,
   code "point_add_field_mul" (PointAdd.X86_64.childBase a .multiply) (PointAdd.X86_64.childBytes .multiply),
   code "point_add_field_add" (PointAdd.X86_64.childBase a .add) (PointAdd.X86_64.childBytes .add),
   code "point_add_field_sub" (PointAdd.X86_64.childBase a .sub) (PointAdd.X86_64.childBytes .sub),
   code "point_encode" enc PointEncode.X86_64.encodeImage,
   code "point_encode_field_pow" (PointEncode.X86_64.powerBase enc) Encode.powerImage,
   code "point_encode_field_mul" (PointEncode.X86_64.multiplyBase enc) Encode.mulImage,
   code "point_encode_field_freeze" (PointEncode.X86_64.freezeBase enc) Encode.freezeImage,
   literal "point_add_coefficient" (PointAdd.X86_64.coefficientRegion a).base PointAdd.X86_64.coefficientBytes,
   literal "point_encode_power_exponent" (PointEncode.X86_64.exponentRegion enc).base
     (toLE 32 (PointEncode.prime - 2)).toArray,
   literal "base_point" (Multiply.basePointRegion anchor).base PublicKey.basePointBytes.toArray]

private def sections (profile : LinkProfile) : List Section :=
  let reducer := Reduction.address anchor
  let text : List (ScalarReduce.X86_64.Text × String) :=
    [(.entry, "scalar_reduce"), (.multiply, "scalar_mul"), (.addition, "scalar_add")]
  [code "sign" anchor image,
   code "expand" (childBase anchor .expand) (Expand.X86_64.expandImage (expandProfile profile)),
   code "hash" (Digest.address anchor) (Digest.rootImage profile),
   literal "prefix_length_32" (Digest.countAddress .nonce anchor) (word 32),
   literal "prefix_length_64" (Digest.countAddress .challenge anchor) (word 64),
   literal "scalar_pool" (ScalarReduce.X86_64.poolRegion reducer).base
     ((ScalarReduce.modulusWords.toArray).flatMap word)] ++
  (text.map fun (kind, name) => code name (kind.address reducer) kind.bytes) ++ pointSections ++ shaSections profile

def report : Json :=
  Json.mkObj [("unix", toJson (sections .unix)), ("windowsBaseline", toJson (sections .windowsBaseline)),
    ("windowsSha", toJson (sections .windowsSha))]

end Crypto.Ed25519.Sign.X86_64.LinkAudit

def main : IO Unit := IO.println Crypto.Ed25519.Sign.X86_64.LinkAudit.report.compress
