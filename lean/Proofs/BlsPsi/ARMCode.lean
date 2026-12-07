import Models.BlsPsiImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsPsi.ARM64

open Arm64

def code : List Instr := (arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk).getD []

theorem decodes : (arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk).isSome = true := by
  decide +kernel

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  unfold code
  generalize h : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = out
  cases out with
  | none => have known := decodes; rw [h] at known; contradiction
  | some _ => rfl

end Crypto.BlsPsi.ARM64
