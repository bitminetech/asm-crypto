import Proofs.KzgShiftVals.RISCVCode
import Proofs.RISCV64.Generated.SailKzgShiftValsDecode
import Proofs.Poly1305.RISCV64SailSchedule

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort

theorem supported_operands : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (i : Nat) (profile : DecodeProfile machine)
    (inside : i < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine i := by
  have checked : i ∈ checkedKzgShiftValsStarts := by
    rw [← Option.some.inj kzgshiftvalsDecodeStartsComplete]
    exact List.mem_range.mpr inside
  exact kzgshiftvalsDecodeAtStarts machine profile i checked

end Crypto.Kzg.ShiftVals.RISCV64
