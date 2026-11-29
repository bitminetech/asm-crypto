import Proofs.Keccak256.Code
import Proofs.HMACSHA256.X86Code

namespace Crypto.Keccak256.X86_64

open X86 Crypto.HMACSHA256
open Crypto.X86_64 (ByteReader byte fields immediate)

/-- Scalar forms present in Keccak and absent from the SHA/HMAC decoder. -/
private def extra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let hasRex := first ≥ 0x40 && first ≤ 0x4f
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  if opcode == 0x0f then
    guard ((← byte bytes) == 0x85)
    return .jcc .ne (← immediate bytes 4)
  let f ← fields bytes rex
  match opcode with
  | 0x33 =>
    guard (rex ≥ 8)
    return .bin .xor .q (.reg f.r) f.rm
  | 0x80 =>
    guard (f.ext = 6 ∧ f.rm.isMem)
    return .bin .xor .b f.rm (.imm (← immediate bytes 1))
  | 0xf7 =>
    guard (rex ≥ 8 ∧ f.ext = 2)
    return .un .not .q f.rm
  | 0xc1 | 0xd1 =>
    guard (rex ≥ 8 ∧ f.ext = 0)
    let count ← if opcode == 0xd1 then pure 1 else byte bytes
    return .rot .rol .q f.rm (.imm8 (BitVec.ofNat 8 count))
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  let instr ← match HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ 0 with
    | some instr => some instr
    | none => do
      let (op, stop) ← (extra bytes).run 0
      return ⟨op, stop⟩
  return instr

def decoded : Option (List (Nat × Instr)) := decodeSequence decodeChunk Instr.len codeBytes 0 instructions

def decodeAt := instructionAt decoded

def instructionFlow (offset : Nat) (instr : Instr) : Option Flow := do
  let target (disp : Val) := (offset : Int) + instr.len + disp.toInt
  match instr.op with
    | .jmp (.rel d) => some (.jump (target d))
    | .jcc _ d => some (.branch (target d))
    | .ret => some .ret
    | .repstrop .. => some .repeat
    | .mov .. | .lea .. | .push .. | .pop .. | .bin .. | .un .. | .rot .. => some .next
    | _ => none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem layout : leafLayout decoded instructionFlow 0x6ff = true := by decide +kernel

end Crypto.Keccak256.X86_64
