import Proofs.BlsG2Add.X86Code

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86

def setZero (r : GPR) : Instr := ⟨.setcc .e (.reg r), 4⟩
def extendZero (r : GPR) : Instr := ⟨.movx .zero .q .b r (.reg r), 4⟩
def negateMask (r : GPR) : Instr := ⟨.un .neg .q (.reg r), 3⟩

def maskDecode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x41,0x0f,0x94,0xc6] then some (setZero .r14)
  else if bytes = #[0x41,0x0f,0x94,0xc7] then some (setZero .r15)
  else if bytes = #[0x41,0x0f,0x94,0xc2] then some (setZero .r10)
  else if bytes = #[0x41,0x0f,0x94,0xc3] then some (setZero .r11)
  else if bytes = #[0x4d,0x0f,0xb6,0xf6] then some (extendZero .r14)
  else if bytes = #[0x4d,0x0f,0xb6,0xff] then some (extendZero .r15)
  else if bytes = #[0x4d,0x0f,0xb6,0xd2] then some (extendZero .r10)
  else if bytes = #[0x4d,0x0f,0xb6,0xdb] then some (extendZero .r11)
  else if bytes = #[0x49,0xf7,0xde] then some (negateMask .r14)
  else if bytes = #[0x49,0xf7,0xdf] then some (negateMask .r15)
  else if bytes = #[0x49,0xf7,0xda] then some (negateMask .r10)
  else if bytes = #[0x49,0xf7,0xdb] then some (negateMask .r11)
  else none

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (maskDecode bytes).orElse (fun _ => Crypto.BlsG2Double.X86_64.decodeChunk bytes)

def decoded := Crypto.Keccak256.decodeSequence decodeChunk Instr.len
  (Crypto.Keccak256.byteLength selectedInstructions) 0 selectedInstructions

def decodeAt := Crypto.Keccak256.instructionAt decoded

theorem exact_image_decodes : decoded.isSome = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem mask_sites :
    decodeAt 425 = some (setZero .r14) ∧ decodeAt 429 = some (extendZero .r14) ∧
    decodeAt 433 = some (negateMask .r14) ∧ decodeAt 661 = some (setZero .r15) ∧
    decodeAt 665 = some (extendZero .r15) ∧ decodeAt 669 = some (negateMask .r15) ∧
    decodeAt 1356 = some (setZero .r10) ∧ decodeAt 1360 = some (extendZero .r10) ∧
    decodeAt 1364 = some (negateMask .r10) ∧ decodeAt 1463 = some (setZero .r11) ∧
    decodeAt 1467 = some (extendZero .r11) ∧ decodeAt 1471 = some (negateMask .r11) := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

end Crypto.BlsG2Add.X86_64
