import Proofs.SHA512Block.RISCV64SeedLengthReverse

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)

def coreLengthCode (code : List LengthOp) : List Op :=
  code.filterMap fun item =>
    match item with
    | .core op => some op
    | _ => none

def lengthSetupCore := coreLengthCode lengthSetup
def lengthWriteCore := coreLengthCode (lengthStore.take 6)
def lengthWriteCoreImage := (final.drop 48).take 6

private theorem execute_core (code : List Op) (s : CPU) :
    lengthRun (code.map Crypto.AES128CTR.RISCV64.Op.core) s = execute code s := by
  simp [lengthRun, execute, List.foldl_map, Crypto.AES128CTR.RISCV64.Op.step]

theorem lengthSetupCore_effect (s : CPU) : execute lengthSetupCore s = lengthRun lengthSetup s := by
  rw [← execute_core]
  have shape : lengthSetupCore.map Crypto.AES128CTR.RISCV64.Op.core = lengthSetup := by decide +kernel
  rw [shape]

theorem lengthWriteCore_effect (s : CPU) :
    execute lengthWriteCore s = lengthRun (lengthStore.take 6) s := by
  rw [← execute_core]
  have shape : lengthWriteCore.map Crypto.AES128CTR.RISCV64.Op.core = lengthStore.take 6 := by decide +kernel
  rw [shape]

theorem lengthWriteCore_decodes :
    lengthSetupImage.mapM decodeChunk = some lengthSetupCore ∧
      lengthWriteCoreImage.mapM decodeChunk = some lengthWriteCore := by decide +kernel

end Crypto.SHA512Block.RISCV64
