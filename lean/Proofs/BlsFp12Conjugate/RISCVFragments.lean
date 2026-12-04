import Proofs.BlsFp12Conjugate.RISCVCopy
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp12ConjugateDecode

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage checkFragment)
open Crypto.RISCV64.SailPort

def allocate : List Op := prepare.take 1
def saveAndPrepare : List Op := prepare.drop 1
def restoreSlots : List Op := ((callerLeave 0).map Op.core).take 13
def finish : List Op := ((callerLeave 0).map Op.core).drop 13

set_option maxRecDepth 16000 in
theorem checked_fragments :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 saveAndPrepare = true ∧
    checkFragment riscvInstructions 40 copyLoop = true ∧
    checkFragment riscvInstructions 58 highArgs = true ∧
    checkFragment riscvInstructions 66 [call] = true ∧
    checkFragment riscvInstructions 70 restoreSlots = true ∧
    checkFragment riscvInstructions 96 finish = true := by
  decide +kernel

set_option maxRecDepth 17000 in
theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp12conjugateDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp12conjugateDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12Conjugate.RISCV64
