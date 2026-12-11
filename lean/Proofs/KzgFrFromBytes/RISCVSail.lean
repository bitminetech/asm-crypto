import Proofs.KzgFrFromBytes.RISCVCode
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64.SailPort
open LeanRV64D

theorem wrapper_valid : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine idx := by
  apply kzgfrfrombytesDecodeAtStarts machine profile idx
  rw [show checkedKzgFrFromBytesStarts = List.range riscvInstructions.length by decide +kernel]
  exact List.mem_range.mpr within

end Crypto.Kzg.FrFromBytes.RISCV64
