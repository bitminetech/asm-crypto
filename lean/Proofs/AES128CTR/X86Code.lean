import Models.AES128CTRImage
import Proofs.AES128CTR.Layout
import Proofs.Poly1305.X86Code

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.HMACSHA256 (Flow)
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeExtra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let rex := if 0x40 ≤ first && first ≤ 0x4f then first - 0x40 else 0
  let opcode ← if 0x40 ≤ first && first ≤ 0x4f then byte bytes else pure first
  let size : Size := if rex.testBit 3 then .q else .d
  if opcode = 0x76 then
    return .jcc .be (← immediate bytes 1)
  if opcode = 0x0f then
    let second ← byte bytes
    if second = 0x89 then return .jcc .ns (← immediate bytes 4)
    let f ← fields bytes rex
    match second with
    | 0x42 => return .cmov .b size f.r f.rm
    | 0x95 =>
      -- In the AES image the byte result is in a legacy low-byte register.
      guard (rex = 0)
      match f.rm with
      | .reg .rdx => return .setcc .ne (.reg .rdx)
      | _ => failure
    | _ => failure
  else
    let f ← fields bytes rex
    match opcode with
    | 0x23 => return .bin .and size (.reg f.r) f.rm
    | 0x29 => return .bin .sub size f.rm (.reg f.r)
    | 0x8d =>
      match f.rm with
      | .mem addr => return .lea size f.r addr
      | _ => failure
    | 0x33 => return .bin .xor size (.reg f.r) f.rm
    | 0xd1 =>
      guard (f.ext = 5)
      return .shift .shr size f.rm (.imm8 1)
    | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some instruction := Crypto.Poly1305.X86_64.decodeChunk bytes then
    return instruction
  let (op, size) ← (decodeExtra bytes).run 0
  return ⟨op, size⟩

def flow (offset : Nat) (instruction : Instr) : Option Flow :=
  match instruction.op with
  | .jcc _ displacement => some (.branch ((offset : Int) + instruction.len + displacement.toInt))
  | .setcc .. | .bswap .. => some .next
  | _ => Crypto.Poly1305.X86_64.flow offset instruction

private def layout := checkedRoutine decodeChunk Instr.len flow

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_layout :
    layout ctrOffset ctrInstructions [(0x3c, expandOffset), (0x65, ctrXorOffset)] (ctrSize - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem expand_layout :
    layout expandOffset expandInstructions
      [(0xc1, bitsliceOffset), (0xce, sboxOffset), (0xe2, bitsliceOffset), (0x153, bitsliceOffset)]
      (expandSize - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_xor_layout :
    layout ctrXorOffset ctrXorInstructions [(0x7d, encrypt4Offset)] (ctrXorSize - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem encrypt4_layout :
    layout encrypt4Offset encrypt4Instructions
      [(0x1e, bitsliceOffset), (0x3e, sboxOffset), (0x64, mixOffset), (0x7c, bitsliceOffset)]
      (encrypt4Size - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 28000000 in
theorem helper_layouts :
    layout bitsliceOffset bitsliceInstructions [] (bitsliceSize - 1) = true ∧
    layout sboxOffset sboxInstructions [] (sboxSize - 1) = true ∧
    layout mixOffset mixInstructions [] (mixSize - 1) = true := by
  decide +kernel

def roundConstantOffset : Nat := expandOffset + 0x34 + 0x142c

def bitsliceDirectionAddress (base : Val) (inverse : Bool) : Val :=
  base + BitVec.ofNat 64 (literalsOffset + (if inverse then 160 else 152))

end Crypto.AES128CTR.X86_64
