import Proofs.BlsG2Add.RISCVCode
import Proofs.RISCV64.Generated.SailBlsG2AddDecode

set_option autoImplicit false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk riscvInstructions machine idx := by
  apply blsg2addDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg2addDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem wrapper_sail : CheckedSailImage riscvInstructions :=
  ⟨by decide +kernel, decoded_official⟩

end Crypto.BlsG2Add.RISCV64
