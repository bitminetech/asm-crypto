import Proofs.BlsFpSqrt.RISCVCode
import Proofs.RISCV64.Generated.SailBlsFpSqrtDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk checkFragment)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem operand_forms : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine idx := by
  have index : idx ∈ checkedBlsFpSqrtStarts := by
    rw [← Option.some.inj blsfpsqrtDecodeStartsComplete]
    exact List.mem_range.mpr within
  exact blsfpsqrtDecodeAtStarts machine profile idx index

end Crypto.BlsFpSqrt.RISCV64
