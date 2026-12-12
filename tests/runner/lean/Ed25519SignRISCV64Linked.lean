import Lean.Data.Json
import Proofs.Ed25519Sign.RISCV64Qualified

/-! The Linux RV64 linked bytes and fetch windows used by the ordinary signing admission. -/
namespace Crypto.Ed25519.Sign.RISCV64.LinkAudit

open Lean Crypto.Ed25519
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (sha512InitialWord)
open Crypto.Reference.SHA512Block (roundConstant)
open EthLib.Base.ByteOrder (toLE)

private def anchor : BitVec 64 := 4096

private structure Section where
  label : String
  offset : Int
  bytes : List Nat
  fetchBytes : Nat
  deriving ToJson

private def literal (label : String) (address : BitVec 64) (bytes : Array UInt8) : Section :=
  ⟨label, (address - anchor).toInt, bytes.toList.map UInt8.toNat, 0⟩

private def code (label : String) (address : BitVec 64) (chunks : List (Array UInt8))
    (fetchBytes : Nat := 2) : Section :=
  { literal label address (chunks.toArray.flatMap id) with fetchBytes }

private def fixedSuffix (label : String) (address : BitVec 64) (chunks : List (Array UInt8))
    (suffix : BitVec 16) : Section :=
  code label address (chunks ++ [(toLE 2 suffix.toNat).toArray]) 0

private def word (n : Nat) : Array UInt8 := (toLE 8 n).toArray

open Crypto.SHA512CallerRebindImage.RISCV64 in
private def shaSections : List Section :=
  let sha := (hashClosure anchor).base
  [fixedSuffix "sha512" sha entry entryFetchSuffix,
   fixedSuffix "sha512_init" (sha + 96#64) init initFetchSuffix,
   fixedSuffix "sha512_update" (sha + 176#64) update updateFetchSuffix,
   fixedSuffix "sha512_final" (sha + 464#64) final finalFetchSuffix,
   fixedSuffix "sha512_blocks" (sha + 784#64) Crypto.SHA512Blocks.Image.RISCV64 0x0001#16,
   literal "sha512_round_constants" (sha + 2328#64)
     ((List.finRange 80).toArray.flatMap fun i => word (roundConstant i).toNat),
   literal "sha512_initial_state" (sha + 2968#64)
     ((List.finRange 8).toArray.flatMap fun i => word (sha512InitialWord i).toNat)]

private def pointSections : List Section :=
  let mul := Multiply.mulBase anchor
  let double := PointMul.RISCV64.doubleBase mul
  let add := PointMul.RISCV64.addBase mul
  let encode := Encode.encodeBase anchor
  let doubleOps : List (PointDouble.Operation × String) :=
    [(.multiply, "mul"), (.add, "add"), (.sub, "sub")]
  let addOps : List (PointAdd.Operation × String) :=
    [(.multiply, "mul"), (.add, "add"), (.sub, "sub")]
  [code "point_mul" mul PointMul.RISCV64.instructions,
   code "point_double" double PointDouble.RISCV64.instructions,
   code "point_add" add PointAdd.RISCV64.instructions,
   code "point_encode" encode PointEncode.RISCV64.encodeInstructions,
   code "point_encode_field_pow" (PointEncode.RISCV64.powerBase encode) FePow.RISCV64.instructions,
   code "point_encode_field_mul" (PointEncode.RISCV64.multiplyBase encode) FeMul.RISCV64.instructions,
   code "point_encode_field_freeze" (PointEncode.RISCV64.freezeBase encode) Freeze.riscvInstructions,
   literal "point_add_coefficient" (PointMul.RISCV64.coefficientRegion mul).base PointAdd.RISCV64.coefficientBytes,
   literal "point_encode_power_exponent" (PointEncode.RISCV64.exponentRegion encode).base PointEncode.inverseExponent.toArray,
   literal "base_point" (Multiply.basePointRegion anchor).base PublicKey.basePointBytes.toArray] ++
  (doubleOps.map fun (op, name) => code ("point_double_field_" ++ name)
    (PointDouble.RISCV64.childBase double op) (PointDouble.RISCV64.childInstructions op)) ++
  (addOps.map fun (op, name) => code ("point_add_field_" ++ name)
    (PointAdd.RISCV64.childBase add op) (PointAdd.RISCV64.childInstructions op))

private def scalarSections : List Section :=
  let reduce := Reduce.reduceBase anchor
  let routines : List (ScalarReduce.RISCV64.Text × String) :=
    [(.entry, "scalar_reduce"), (.multiply, "scalar_mul"), (.addition, "scalar_add")]
  routines.map (fun (routine, name) => code name (routine.address reduce) routine.bytes) ++
  [literal "scalar_pool" (Arithmetic.pool anchor).base (ScalarReduce.modulusWords.toArray.flatMap word)]

private def sections : List Section :=
  [code "sign" anchor (image ++ [fetchSuffix]) 0,
   code "expand" (expandBase anchor) Expand.RISCV64.expandImage,
   code "hash" (Digest.hashBase anchor) (Hash.RISCV64.unixImage ++ [Hash.RISCV64.fetchSuffix]) 0,
   literal "prefix_length_32" (Digest.countAddress .nonce anchor) (word 32),
   literal "prefix_length_64" (Digest.countAddress .challenge anchor) (word 64)] ++
  scalarSections ++ pointSections ++ shaSections

def report : Json := Json.mkObj [("unix", toJson sections)]

end Crypto.Ed25519.Sign.RISCV64.LinkAudit

def main : IO Unit := IO.println Crypto.Ed25519.Sign.RISCV64.LinkAudit.report.compress
