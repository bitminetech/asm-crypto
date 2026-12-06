import Proofs.KzgBlobToPoly.RISCVCode
import Proofs.RISCV64.Generated.SailKzgBlobToPolyDecode
import Proofs.Poly1305.RISCV64SailSchedule

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64.SailPort
open LeanRV64D

theorem wrapper_valid : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine idx := by
  apply kzgblobtopolyDecodeAtStarts machine profile idx
  rw [← Option.some.inj kzgblobtopolyDecodeStartsComplete]
  exact List.mem_range.mpr within

end Crypto.Kzg.BlobToPoly.RISCV64
