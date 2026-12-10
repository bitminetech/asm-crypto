import Proofs.BlsG1Double.RISCVStandardEntry
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < Crypto.BlsG1Double.StandardImage.riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Double.StandardImage.riscvInstructions machine idx := by
  apply blsg1doublestandardDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg1doublestandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem wrapper_sail : CheckedSailImage Crypto.BlsG1Double.StandardImage.riscvInstructions :=
  ⟨by decide +kernel, decoded_official⟩

theorem aes_exact_code :
    (Crypto.BlsG1Double.StandardImage.riscvInstructions.take code.length).mapM Crypto.AES128CTR.RISCV64.decodeChunk = some (code.map .core) := by
  decide +kernel

open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def sites : List (Stage × Nat) := List.zip stages Crypto.BlsG1Double.StandardImage.riscvCalls

def checkedSites : List (Stage × Nat) → Nat → Bool
  | [], cursor => cursor == 272
  | (stage, site) :: tail, cursor =>
    (cursor + argumentBytes stage == site) && (site % 2 == 0) &&
      checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions cursor ((arguments stage ++ [call stage site]).map .core) &&
      checkedSites tail (site+4)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 10000000 in
theorem exact_sites : checkedSites sites 52 = true := by decide +kernel

theorem wrapper_sites :
    checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions 0 (capture.map .core) = true ∧
    checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions 272 (testArgs.map .core) = true ∧
    checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions 280 (testCycle.map .core) = true ∧
    checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions 296 (selectArgs.map .core) = true ∧
    checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions 314 (selectCycle.map .core) = true ∧
    checkFragment Crypto.BlsG1Double.StandardImage.riscvInstructions 350 (release.map .core) = true := by
  decide +kernel

end Crypto.BlsG1Double.Standard.RISCV64
