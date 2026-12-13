import Models.ChaCha20Image
import Proofs.Keccak256.ARM64Code

namespace Crypto.ChaCha20.ARM64

open Crypto.HMACSHA256

def xorBodyOffset : Nat := xorOffset + 16

def blockCode : Option (List (Nat × Arm64.Instr)) :=
  Crypto.Keccak256.decodeSequence Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4)
    blockSize 0 blockInstructions

def callBlock : Arm64.Instr := .bl (-784#64)

def xorCode : Option (List (Nat × Arm64.Instr)) :=
  Crypto.Keccak256.decodeSequence Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4)
    xorSize 0 xorInstructions

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem block_layout :
    Crypto.Keccak256.leafLayout blockCode Crypto.Keccak256.ARM64.instructionFlow 0x2a4 = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem xor_layout :
    let routine : Routine := ⟨xorOffset, xorInstructions.foldl (· ++ ·) #[]⟩
    checkedLayout routine (fun offset => do
      let i ← Crypto.Keccak256.instructionAt xorCode offset
      let flow ← match i with
        | .bl d => some (.call ((xorOffset + offset : Nat) + d.toInt))
        | _ => Crypto.Keccak256.ARM64.instructionFlow (xorOffset + offset) i
      return (4, flow)) [(0x60, blockOffset)] 0xe0 = true :=
  by decide +kernel

end Crypto.ChaCha20.ARM64
