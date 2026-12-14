import Models.BlsFp2SqrtImage
import Proofs.AES128CTR.X86Code

namespace Crypto.BlsFp2Sqrt.X86_64

/-- The linker chooses the scalar or ADX field implementation for the entire call tree. -/
class SqrtBuild where
  adx : Bool


variable [build : SqrtBuild]

def wrapperBytes := if build.adx then x86ADXInstructions else x86Instructions

def powerDelta := if build.adx then x86ADXPowerDelta else x86PowerDelta

open X86
open Crypto.X86_64 (ByteReader byte fields)

private def decodeWrapper (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x40 ≤ rex ∧ rex ≤ 0x4f)
  let opcode ← byte bytes
  if opcode = 0x0f then
    let secondary ← byte bytes
    let operands ← fields bytes (rex - 0x40)
    match secondary with
    | 0x44 => return .cmov .e .q operands.r operands.rm
    | 0x94 =>
      guard (rex = 0x41)
      match operands.rm with
      | .reg .r12 | .reg .r13 => return .setcc .e operands.rm
      | _ => failure
    | _ => failure
  else
    let operands ← fields bytes (rex - 0x40)
    match opcode with
    | 0x0b =>
      guard (rex = 0x48)
      return .bin .or .q (.reg operands.r) operands.rm
    | 0x84 =>
      guard (rex = 0x45)
      match operands.rm with
      | .reg .r12 | .reg .r13 => return .bin .test .b operands.rm (.reg operands.r)
      | _ => failure
    | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some inst := Crypto.AES128CTR.X86_64.decodeChunk bytes then
    return inst
  let (op, len) ← (decodeWrapper bytes).run 0
  guard (len = bytes.size)
  return ⟨op, len⟩

/-- The linked symbol has twelve one-byte NOPs after its return. -/
def instructionBytes := wrapperBytes.take 170

theorem unreachable_padding : wrapperBytes.drop 170 = List.replicate 12 #[0x90] := by
  cases build with | mk adx => cases adx <;> decide +kernel

def code : List Instr := (instructionBytes.mapM decodeChunk).getD []

set_option maxRecDepth 16000 in
theorem decodes : (instructionBytes.mapM decodeChunk).isSome = true := by
  cases build with | mk adx => cases adx <;> decide +kernel

theorem exact_code : instructionBytes.mapM decodeChunk = some code := by
  unfold code
  generalize h : instructionBytes.mapM decodeChunk = result
  cases result with
  | none => have hd := decodes; rw [h] at hd; contradiction
  | some _ => rfl

def branchOffsets : List (Nat × Instr) :=
  ((List.range code.length).zip code).filterMap fun (index, inst) =>
    match inst.op with
    | .jcc .. | .jmp .. => some (((code.take index).map Instr.len).sum, inst)
    | _ => none

theorem branches_exact : branchOffsets =
    [(157, ⟨.jcc .ne (-22#64), 2⟩),
     (415, ⟨.jcc .ne (-22#64), 2⟩),
     (482, ⟨.jcc .e 204#64, 6⟩),
     (690, ⟨.jmp (.rel 5#64), 2⟩)] := by
  cases build with | mk adx => cases adx <;> decide +kernel

end Crypto.BlsFp2Sqrt.X86_64
