import Proofs.Keccak256.Code
import Proofs.HMACSHA256.ARM64Code
import Proofs.ARM64.Decode

namespace Crypto.Keccak256.ARM64

open Crypto.HMACSHA256 Crypto.ARM64.Imported

def decodeChunk (bytes : Array UInt8) : Option Arm64.Instr :=
  HMACSHA256.ARM64.decodeAt ⟨0, bytes⟩ 0

def decoded : Option (List (Nat × Arm64.Instr)) :=
  decodeSequence decodeChunk (fun _ => 4) codeBytes 0 instructions

def decodeAt := instructionAt decoded

def instructionFlow (offset : Nat) (instr : Arm64.Instr) : Option Flow := do
  let target (disp : BitVec 64) := (offset : Int) + disp.toInt
  match instr with
    | .b d => some (.jump (target d))
    | .bCond _ d | .cbz _ _ _ d => some (.branch (target d))
    | .ret .lr => some .ret
    | .ret _ => none
    | i => if permittedInstruction i then some .next else none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem layout : leafLayout decoded instructionFlow 0x5b8 = true := by decide +kernel

end Crypto.Keccak256.ARM64
