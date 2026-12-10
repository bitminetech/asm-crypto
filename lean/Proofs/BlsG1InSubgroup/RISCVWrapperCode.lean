import Proofs.BlsG1InSubgroup.NativeLayout
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage checkFragment)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

def wrapperCode : List Op :=
  (riscvInstructions.mapM decodeChunk).getD []

def wrapperSpan (first count : Nat) : List Op :=
  (wrapperCode.drop first).take count

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsg1insubgroupDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsg1insubgroupDecodeStartsComplete]
  exact List.mem_range.mpr fits

set_option maxRecDepth 22000 in
set_option maxHeartbeats 11000000 in
theorem wrapper_fragments :
    checkFragment riscvInstructions 0 (wrapperSpan 0 16) = true ∧
    checkFragment riscvInstructions 32 (wrapperSpan 16 3) = true ∧
    checkFragment riscvInstructions 60 (wrapperSpan 25 4) = true ∧
    checkFragment riscvInstructions 76 (wrapperSpan 30 4) = true ∧
    checkFragment riscvInstructions 92 (wrapperSpan 35 3) = true ∧
    checkFragment riscvInstructions 120 (wrapperSpan 44 3) = true ∧
    checkFragment riscvInstructions 130 (wrapperSpan 48 3) = true ∧
    checkFragment riscvInstructions 144 (wrapperSpan 52 4) = true ∧
    checkFragment riscvInstructions 160 (wrapperSpan 57 3) = true ∧
    checkFragment riscvInstructions 170 (wrapperSpan 61 3) = true ∧
    checkFragment riscvInstructions 180 (wrapperSpan 65 4) = true ∧
    checkFragment riscvInstructions 218 (wrapperSpan 77 5) = true ∧
    checkFragment riscvInstructions 236 (wrapperSpan 83 3) = true ∧
    checkFragment riscvInstructions 248 (wrapperSpan 87 3) = true ∧
    checkFragment riscvInstructions 260 (wrapperSpan 91 3) = true ∧
    checkFragment riscvInstructions 270 (wrapperSpan 95 3) = true ∧
    checkFragment riscvInstructions 280 (wrapperSpan 99 3) = true ∧
    checkFragment riscvInstructions 304 (wrapperSpan 107 5) = true := by
  decide +kernel

#print axioms wrapper_sail_image
#print axioms wrapper_fragments

end Crypto.BlsG1InSubgroup.RISCV64
