import Models.Poly1305Image
import Models.ChaCha20Image
import Proofs.Keccak256.ARM64Code
import Proofs.Poly1305.Layout

namespace Crypto.Poly1305.ARM64

open Crypto.HMACSHA256
open Crypto.ARM64.Imported (permittedInstruction)
open Crypto.Keccak256 (decodeSequence instructionAt)
open Crypto.Keccak256.ARM64 (decodeChunk)

def flow (offset : Nat) (instr : Arm64.Instr) : Option Flow :=
  let target (d : BitVec 64) := (offset : Int) + d.toInt
  match instr with
  | .bl d => some (.call (target d))
  | .addSubCarry .. | .dataProc3 .. | .condSelect .. => some .next
  | _ => Crypto.Keccak256.ARM64.instructionFlow offset instr

def decoded (bytes : List (Array UInt8)) : Option (List (Nat × Arm64.Instr)) :=
  decodeSequence decodeChunk (fun _ => 4) (4 * bytes.length) 0 bytes

private def layout := linkedLayout decodeChunk (fun _ => 4) flow

def chachaBlockOffset : Nat := 0x290
def chachaXorOffset : Nat := chachaBlockOffset + Crypto.ChaCha20.ARM64.xorOffset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem helper_layouts :
    layout initOffset initInstructions [] 0x48 = true ∧
    layout blocksOffset blocksInstructions [] 0xd8 = true ∧
    layout emitOffset emitInstructions [] 0x30 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem mac_layout :
    layout macOffset macInstructions
      [(0x3c, initOffset), (0x50, blocksOffset), (0x9c, blocksOffset), (0xa8, emitOffset)]
      0xcc = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem aead_layouts :
    layout encryptOffset encryptInstructions
      [(0x60, chachaBlockOffset), (0x6c, initOffset), (0x90, chachaXorOffset),
        (0xa8, blocksOffset), (0xbc, blocksOffset), (0xdc, blocksOffset), (0xe8, emitOffset)]
      0x130 = true ∧
    layout decryptOffset decryptInstructions
      [(0x6c, chachaBlockOffset), (0x78, initOffset), (0x98, blocksOffset),
        (0xac, blocksOffset), (0xcc, blocksOffset), (0xd8, emitOffset), (0x11c, chachaXorOffset)]
      0x14c = true := by decide +kernel

end Crypto.Poly1305.ARM64
