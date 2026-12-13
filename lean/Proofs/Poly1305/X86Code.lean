import Models.Poly1305Image
import Proofs.ChaCha20.X86Code
import Proofs.Poly1305.Layout

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.HMACSHA256 (Flow)

private def arithmetic (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  guard (first ≥ 0x48 ∧ first ≤ 0x4f)
  let rex := first - 0x40
  let opcode ← byte bytes
  if opcode = 0x0f then
    let second ← byte bytes
    let f ← fields bytes rex
    match second with
    | 0x45 => return .cmov .ne .q f.r f.rm
    | 0xaf => return .imulr .q f.r f.rm none
    | _ => failure
  else
    let f ← fields bytes rex
    match opcode with
    | 0x11 => return .bin .adc .q f.rm (.reg f.r)
    | 0x13 => return .bin .adc .q (.reg f.r) f.rm
    | 0x19 => return .bin .sbb .q f.rm (.reg f.r)
    | 0x6b => return .imulr .q f.r f.rm (some (← immediate bytes 1))
    | 0x83 =>
      guard (f.ext = 2)
      return .bin .adc .q f.rm (.imm (← immediate bytes 1))
    | 0xf7 =>
      if f.ext = 0 then return .bin .test .q f.rm (.imm (← immediate bytes 4))
      guard (f.ext = 4)
      return .muldiv .mul .q f.rm
    | 0xc7 =>
      guard (f.ext = 0)
      return .mov .q f.rm (.imm (← immediate bytes 4))
    | 0xc1 =>
      guard (f.ext = 5)
      return .shift .shr .q f.rm (.imm8 (BitVec.ofNat 8 (← byte bytes)))
    | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.ChaCha20.X86_64.decodeChunk bytes then return i
  if bytes[0]? = some 0x0f ∧ bytes[1]? = some 0x82 then
    let (d, len) ← (immediate bytes 4).run 2
    return ⟨.jcc .b d, len⟩
  let (op, len) ← (arithmetic bytes).run 0
  return ⟨op, len⟩

def decoded (bytes : List (Array UInt8)) : Option (List (Nat × Instr)) :=
  decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes

def flow (offset : Nat) (i : Instr) : Option Flow :=
  match i.op with
  | .call (.rel d) => some (.call ((offset : Int) + i.len + d.toInt))
  | .movx .. | .cmov .. | .imulr .. | .muldiv .mul .. | .shift .. => some .next
  | _ => Crypto.Keccak256.X86_64.instructionFlow offset i

private def layout := linkedLayout decodeChunk Instr.len flow

def chachaBlockOffset : Nat := 0x300
def chachaXorOffset : Nat := chachaBlockOffset + Crypto.ChaCha20.X86_64.xorOffset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem helper_layouts :
    layout initOffset initInstructions [] (initSize - 1) = true ∧
    layout blocksOffset blocksInstructions [] (blocksSize - 1) = true ∧
    layout emitOffset emitInstructions [] (emitSize - 1) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem mac_layout :
    layout macOffset macInstructions [(0x25, initOffset), (0x4a, blocksOffset), (0xac, blocksOffset), (0xb7, emitOffset)]
      (macSize - 1) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem aead_layouts :
    layout encryptOffset encryptInstructions
      [(0x4c, chachaBlockOffset), (0x5a, initOffset), (0x79, chachaXorOffset), (0xab, blocksOffset), (0xd1, blocksOffset), (0x10f, blocksOffset), (0x121, emitOffset)]
      (encryptSize - 1) = true ∧
    layout decryptOffset decryptInstructions
      [(0x5b, chachaBlockOffset), (0x69, initOffset), (0x9f, blocksOffset), (0xc5, blocksOffset), (0x103, blocksOffset), (0x115, emitOffset), (0x160, chachaXorOffset)]
      (decryptSize - 1) = true := by decide +kernel

end Crypto.Poly1305.X86_64
