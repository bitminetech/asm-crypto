import Proofs.P256ModMul.RISCVCode
import Proofs.RISCV64.Generated.SailP256ModMulDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.P256.ModMul.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk checkFragment)
open Crypto.RISCV64.SailPort
open LeanRV64D

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem image_checked : checkFragment instructions 0 program = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem operand_forms : (instructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk instructions machine idx := by
  have index : idx ∈ checkedP256ModMulStarts := by
    rw [← Option.some.inj p256modmulDecodeStartsComplete]
    exact List.mem_range.mpr within
  exact p256modmulDecodeAtStarts machine profile idx index

end Crypto.P256.ModMul.RISCV64
