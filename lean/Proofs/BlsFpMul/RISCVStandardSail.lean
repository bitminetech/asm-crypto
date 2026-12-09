import Proofs.BlsFpMul.RISCVStandardCode
import Proofs.RISCV64.Generated.SailBlsFpMulStandardDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpMul.RISCV64.StandardCall

open Crypto.Poly1305.RISCV64 (Op decodeChunk checkFragment)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem image_checked : checkFragment Standard.riscvInstructions 0 stagedCode = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem operand_forms : (Standard.riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < Standard.riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk Standard.riscvInstructions machine idx := by
  have index : idx ∈ checkedBlsFpMulStandardStarts := by
    rw [← Option.some.inj blsfpmulstandardDecodeStartsComplete]
    exact List.mem_range.mpr within
  exact blsfpmulstandardDecodeAtStarts machine profile idx index

end Crypto.BlsFpMul.RISCV64.StandardCall
