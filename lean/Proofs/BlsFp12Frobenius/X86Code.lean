import Models.BlsFp12FrobeniusImage
import Proofs.AES128CTR.X86Code
import Proofs.X86_64.Observations
import X86.Theorems

namespace Crypto.BlsFp12Frobenius.X86_64

class FeatureProfile where
  accelerated : Bool

abbrev hasADX [FeatureProfile] := FeatureProfile.accelerated

def selectedInstructions [FeatureProfile] := if hasADX then x86ShaInstructions else x86Instructions
def negDelta [FeatureProfile] := if hasADX then x86ShaNegateDelta else x86NegateDelta

variable [FeatureProfile]

open X86
open Crypto.X86_64 (ByteReader byte fields dataAccesses)
open Crypto.ARM64.Imported (DataAccess)

def indexOperand (offset : Val) : Ea := {base := some .rax, index := some .r13, scale := .s4, disp := offset}

def positionLoad : Instr := ⟨.movx .zero .d .w .r14 (.mem (indexOperand 0)), 5⟩
def degreeLoad : Instr := ⟨.movx .zero .d .w .r15 (.mem (indexOperand 2)), 6⟩

private def decodeHalfword (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  guard (0x40 ≤ first && first ≤ 0x47)
  let opcode ← byte bytes
  let suffix ← byte bytes
  guard (opcode = 0x0f ∧ suffix = 0xb7)
  let f ← fields bytes (first - 0x40)
  match f.rm with
  | .mem ea => return .movx .zero .d .w f.r (.mem ea)
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some op := Crypto.AES128CTR.X86_64.decodeChunk bytes then return op
  let (op, width) ← (decodeHalfword bytes).run 0
  guard (width = bytes.size)
  return ⟨op, width⟩

theorem position_decodes : decodeChunk #[0x46, 0x0f, 0xb7, 0x34, 0xa8] = some positionLoad := by
  decide +kernel

theorem degree_decodes : decodeChunk #[0x46, 0x0f, 0xb7, 0x7c, 0xa8, 2] = some degreeLoad := by
  decide +kernel

theorem linked_decodes : (selectedInstructions.mapM decodeChunk).isSome = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

theorem table_load_access (s : Cpu) :
    dataAccesses positionLoad s = some [⟨false, (indexOperand 0).addr s (s.rip + 5#64), 2⟩] ∧
    dataAccesses degreeLoad s = some [⟨false, (indexOperand 2).addr s (s.rip + 6#64), 2⟩] :=
  ⟨rfl, rfl⟩

end Crypto.BlsFp12Frobenius.X86_64
