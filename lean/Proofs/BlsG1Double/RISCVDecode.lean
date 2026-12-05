import Proofs.BlsG1Double.RISCVEntry
import Proofs.RISCV64.Generated.SailBlsG1DoubleDecode
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false

namespace Crypto.BlsG1Double.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk riscvInstructions machine idx := by
  apply blsg1doubleDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg1doubleDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem wrapper_sail : CheckedSailImage riscvInstructions :=
  ⟨by decide +kernel, decoded_official⟩

theorem aes_exact_code :
    (riscvInstructions.take code.length).mapM Crypto.AES128CTR.RISCV64.decodeChunk = some (code.map .core) := by
  decide +kernel

open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def sites : List (Stage × Nat) := List.zip stages riscvCalls

def checkedSites : List (Stage × Nat) → Nat → Bool
  | [], cursor => cursor == 272
  | (stage, site) :: tail, cursor =>
    (cursor + argumentBytes stage == site) && (site % 2 == 0) &&
      checkFragment riscvInstructions cursor ((arguments stage ++ [call stage site]).map .core) &&
      checkedSites tail (site+4)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 10000000 in
theorem exact_sites : checkedSites sites 52 = true := by decide +kernel

theorem wrapper_sites :
    checkFragment riscvInstructions 0 (capture.map .core) = true ∧
    checkFragment riscvInstructions 272 (testArgs.map .core) = true ∧
    checkFragment riscvInstructions 280 (testCycle.map .core) = true ∧
    checkFragment riscvInstructions 296 (selectArgs.map .core) = true ∧
    checkFragment riscvInstructions 314 (selectCycle.map .core) = true ∧
    checkFragment riscvInstructions 350 (release.map .core) = true := by
  decide +kernel

end Crypto.BlsG1Double.RISCV64
