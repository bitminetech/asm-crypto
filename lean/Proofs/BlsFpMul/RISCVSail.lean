import Proofs.BlsFpMul.RISCVCode
import Proofs.RISCV64.Generated.SailBlsFpMulDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk checkFragment)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem image_checked : checkFragment riscvInstructions 0 code = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem operand_forms : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine idx := by
  have index : idx ∈ checkedBlsFpMulStarts := by
    rw [← Option.some.inj blsfpmulDecodeStartsComplete]
    exact List.mem_range.mpr within
  exact blsfpmulDecodeAtStarts machine profile idx index

end Crypto.BlsFpMul.RISCV64
