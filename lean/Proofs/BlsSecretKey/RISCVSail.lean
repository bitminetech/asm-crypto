import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem operand_forms : (instructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_decode (machine : RegisterMachine) (index : Nat) (profile : DecodeProfile machine)
    (inside : index < instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk instructions machine index := by
  apply blssecretkeyDecodeAtStarts machine profile
  rw [← Option.some.inj blssecretkeyDecodeStartsComplete]
  exact List.mem_range.mpr inside

end Crypto.BlsSecretKey.RISCV64
