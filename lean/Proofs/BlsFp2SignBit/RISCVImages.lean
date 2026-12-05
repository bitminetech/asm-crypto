import Proofs.BlsFp2SignBit.RISCVEntry
import Proofs.BlsFpSignBit.RISCVSchedule
import Proofs.RISCV64.Generated.SailBlsFp2SignBitDecode

namespace Crypto.BlsFp2SignBit.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op checkFragment decodeChunk)

def executable : List (Array UInt8) := riscvInstructions.take (riscvInstructions.length - 4)

inductive Image
  | wrapper
  | sign (r : Crypto.BlsFpSignBit.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => executable
  | .sign r => r.bytes

def Image.address (base : Addr) : Image → Addr
  | .wrapper => base
  | .sign r => r.address (signBase base)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem Image.valid (r : Image) : (r.bytes.all fun b => (decodeChunk b).any validPoly) = true := by
  cases r with
  | wrapper => decide +kernel
  | sign r =>
    cases r with
    | wrapper => decide +kernel
    | child r =>
      cases r
      · exact Crypto.BlsFpCanonical.RISCV64.wrapper_valid
      · exact Crypto.BlsFpMul.RISCV64.operand_forms

theorem Image.certificate (r : Image) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk r.bytes m i := by
  cases r with
  | wrapper =>
    apply blsfp2signbitDecodeAtStarts m profile
    rw [← Option.some.inj blsfp2signbitDecodeStartsComplete]
    exact List.mem_range.mpr inside
  | sign r =>
    cases r with
    | wrapper =>
      apply blsfpsignbitDecodeAtStarts m profile
      rw [← Option.some.inj blsfpsignbitDecodeStartsComplete]
      exact List.mem_range.mpr inside
    | child r =>
      cases r
      · exact Crypto.BlsFpCanonical.RISCV64.wrapper_certificate m i profile inside
      · exact Crypto.BlsFpMul.RISCV64.sail_certificate m i profile inside

def firstTransfer := beforeFirst ++ [firstCall]
def secondTransfer := beforeSecond ++ [secondCall]

theorem prefix_checked : checkFragment executable 0 firstTransfer = true := by decide +kernel
theorem second_checked : checkFragment executable 40 secondTransfer = true := by decide +kernel
theorem preparation_checked : checkFragment executable 50 prepareFold = true := by decide +kernel
theorem fold_checked : checkFragment executable 58 foldStep = true := by decide +kernel
theorem selection_checked : checkFragment executable 74 selectSign = true := by decide +kernel
theorem restore_checked : checkFragment executable 100 restore = true := by decide +kernel

end Crypto.BlsFp2SignBit.RISCV64
