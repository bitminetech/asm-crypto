import Models.BlsKeyValidatePointImage
import Proofs.BlsG1Uncompress.X86Code
import Proofs.BlsG1InSubgroup.X86WrapperProbe
import Proofs.AES128CTR.X86Code
import Proofs.BlsG1Decode.NativeLayout
import Proofs.Keccak256.InstructionBytes

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86
open Crypto.BlsKeyValidatePoint.Image
open Crypto.Keccak256 (decodeSequence instructionAt)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x83, 0xbc, 0x24, 0x90, 0x00, 0x00, 0x00, 0x00] then
    some ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 0x90#64 }) (.imm 0), 9⟩
  else BlsG1Uncompress.X86_64.decodeChunk bytes

def bytes (accelerated : Bool) := if accelerated then x86ADXInstructions else x86Instructions

theorem profiles_same_wrapper : bytes true = bytes false := by decide +kernel

def wrapperInstruction (accelerated : Bool) (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len 437 0 (bytes accelerated)) offset

def wrapperFlow (accelerated : Bool) (offset : Nat) := do
  let i ← wrapperInstruction accelerated offset
  let flow ← Crypto.AES128CTR.X86_64.flow offset i
  pure (i.len, flow)

theorem wrapper_layout (accelerated : Bool) :
    BlsG1Decode.checkedLayout (wrapperFlow accelerated) 437 [(27, -22880), (111, -23984)] [413, 436] = true := by
  cases accelerated <;> decide +kernel

end Crypto.BlsKeyValidatePoint.X86_64
