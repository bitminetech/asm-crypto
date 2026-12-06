import Proofs.Ed25519ScalarMul.RISCV64Serial
import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Ed25519.ScalarMul.RISCV64

open Crypto.Ed25519.ScalarMulImage.RISCV64 (instructions)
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
  have index : idx ∈ checkedEd25519ScalarMulStarts := by
    rw [← Option.some.inj ed25519scalarmulDecodeStartsComplete]
    exact List.mem_range.mpr within
  exact ed25519scalarmulDecodeAtStarts machine profile idx index

end Crypto.Ed25519.ScalarMul.RISCV64
