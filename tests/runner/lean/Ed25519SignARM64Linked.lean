import Lean.Data.Json
import Proofs.Ed25519Sign.ARM64RootResources

/-! Export the exact child programs and literal data required by the ARM64 signer's ordinary admission. -/
namespace Crypto.Ed25519.Sign.ARM64.LinkAudit

open Lean Crypto.Ed25519
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.Reference (sha512InitialWord)
open Crypto.Reference.SHA512Block (Word roundConstant)
open EthLib.Base.ByteOrder (toLE)

private def anchor : Word := 4096

private structure Section where
  label : String
  offset : Int
  bytes : List Nat
  deriving ToJson

private def relative (address : Word) : Int := (address - anchor).toInt

private def code (label : String) (p : Arm64.Program) : Section :=
  ⟨label, relative p.base, p.code.map BitVec.toNat⟩

private def literal (label : String) (address : Word) (bs : Array UInt8) : Section :=
  ⟨label, relative address, bs.toList.map UInt8.toNat⟩

private def word (n : Nat) : Array UInt8 := (toLE 8 n).toArray

private def shaSections (profile : LinkProfile) : List Section :=
  let hash := anchor + 880#64
  let sha := Hash.ARM64.shaBase profile hash
  let installed : List (Expander.SHAPiece × String) := [(Expander.SHAPiece.oneShot, "sha512"), (.init, "sha512_init"),
    (.update, "sha512_update"), (.final, "sha512_final"), (.blocks, "sha512_blocks")]
  let padding : List (Fin 7) := List.finRange 7
  (installed ++ padding.map (fun (i : Fin 7) => (Expander.SHAPiece.padding i, "sha512_padding_" ++ toString i.val))).map
    (fun (piece, name) => code name (piece.program (sha + BitVec.ofNat 64 piece.start))) ++
  [literal "sha512_round_constants" (sha + 1640#64)
      ((List.finRange 80).toArray.flatMap fun i => word (roundConstant i).toNat),
   literal "sha512_initial_state" (sha + 2280#64)
      ((List.finRange 8).toArray.flatMap fun i => word (sha512InitialWord i).toNat),
   literal "sha512_single_block_count" (sha + 2344#64) (word 1)]

private def pointSections : List Section :=
  let mul := anchor + 2272#64
  let double := PointMul.ARM64.doubleBase mul
  let add := PointMul.ARM64.addBase mul
  let enc := Encode.childBase anchor
  let pow := (PointEncode.ARM64.powerRegion enc).base
  let coeff := (PointAdd.ARM64.coefficientRegion add).base
  [code "point_mul" (PointMul.ARM64.pointMulProgram mul),
   code "point_double" (PointDouble.ARM64.program double),
   code "point_double_field_mul" (PointDouble.ARM64.childImage double .multiply),
   code "point_double_field_add" (PointDouble.ARM64.childImage double .add),
   code "point_double_field_sub" (PointDouble.ARM64.childImage double .sub),
   code "point_add" (PointAdd.ARM64.program add),
   code "point_add_field_mul" (PointAdd.ARM64.childImage add .multiply),
   code "point_add_field_add" (PointAdd.ARM64.childImage add .add),
   code "point_add_field_sub" (PointAdd.ARM64.childImage add .sub),
   code "point_encode" (PointEncode.ARM64.image enc),
   code "point_encode_field_pow" (FePow.ARM64.powerProgram pow),
   code "point_encode_field_mul" (FeMul.ARM64.image (PointEncode.ARM64.multiplyRegion enc).base),
   code "point_encode_field_freeze" (Freeze.ARM64.image (PointEncode.ARM64.freezeRegion enc).base),
   literal "point_add_coefficient" coeff PointAdd.ARM64.coefficientBytes,
   literal "point_encode_power_exponent" (PointEncode.ARM64.exponentRegion enc).base
     (toLE 32 (PointEncode.prime - 2)).toArray,
   literal "base_point" (Multiply.basePointRegion anchor).base PublicKey.basePointBytes.toArray]

private def sections (profile : LinkProfile) : List Section :=
  let reducer := Reduce.childBase anchor
  let text : List (ScalarReduce.ARM64.Text × String) :=
    [(.entry, "scalar_reduce"), (.multiply, "scalar_mul"), (.addition, "scalar_add")]
  [code "sign" (program anchor),
   code "expand" (Expand.ARM64.expandProgram (Expander.linkProfile profile) (anchor + 720#64)),
   code "hash" (Hash.ARM64.linkedProgram profile (anchor + 880#64)),
   literal "prefix_length_32" (anchor + 1008#64) (word 32),
   literal "prefix_length_64" (anchor + 1016#64) (word 64),
   literal "scalar_pool" (ScalarReduce.ARM64.poolRegion reducer).base
     ((ScalarReduce.modulusWords.toArray).flatMap word)] ++
  (text.map fun (kind, name) => code name (kind.program reducer)) ++ pointSections ++ shaSections profile

def report : Json :=
  Json.mkObj [("unix", toJson (sections .unix)), ("windowsBaseline", toJson (sections .windowsBaseline)),
    ("windowsSha", toJson (sections .windowsSha))]

end Crypto.Ed25519.Sign.ARM64.LinkAudit

def main : IO Unit := IO.println Crypto.Ed25519.Sign.ARM64.LinkAudit.report.compress
