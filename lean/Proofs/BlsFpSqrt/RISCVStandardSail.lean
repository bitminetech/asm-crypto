import Proofs.BlsFpSqrt.RISCVStandardPaired
import Proofs.RISCV64.Generated.SailBlsFpSqrtStandardDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Poly1305.RISCV64 (Op decodeChunk checkFragment)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem operand_forms : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine idx := by
  have index : idx ∈ checkedBlsFpSqrtStandardStarts := by
    rw [← Option.some.inj blsfpsqrtstandardDecodeStartsComplete]
    exact List.mem_range.mpr within
  exact blsfpsqrtstandardDecodeAtStarts machine profile idx index

end Crypto.BlsFpSqrt.RISCV64.Standard
