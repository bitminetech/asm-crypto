import Proofs.BlsG1AddAffine.RISCVEntry
import Proofs.RISCV64.Generated.SailBlsG1AddAffineDecode
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment CheckedSailImage)

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk riscvInstructions machine idx := by
  apply blsg1addaffineDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg1addaffineDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem wrapper_sail : CheckedSailImage riscvInstructions :=
  ⟨by decide +kernel, decoded_official⟩

theorem capture_code : checkFragment riscvInstructions 0 (capture.map .core) = true := by decide +kernel

end Crypto.BlsG1AddAffine.RISCV64
