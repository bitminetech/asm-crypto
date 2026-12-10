import Proofs.BlsFpFromBytes.RISCVStandardCode
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64.SailPort
open LeanRV64D

theorem wrapper_valid : (Crypto.BlsFpFromBytes.Standard.riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < Crypto.BlsFpFromBytes.Standard.riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions machine idx := by
  apply blsfpfrombytesstandardDecodeAtStarts machine profile idx
  have complete := Option.some.inj blsfpfrombytesstandardDecodeStartsComplete
  rw [← complete]
  exact List.mem_range.mpr within

end Crypto.BlsFpFromBytes.StandardRISCV64
