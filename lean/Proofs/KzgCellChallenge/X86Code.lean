import Models.KzgCellChallengeImage
import Proofs.HMACSHA256.X86Code

namespace Crypto.Kzg.CellChallenge.X86_64

open Crypto.HMACSHA256 X86
open Crypto.X86_64 (ByteReader byte fields immediate)

inductive Image where
  | linuxProbe | linuxRunner | windowsProbe | windowsRunner | macosProbe
  deriving DecidableEq

def Image.linked : Image → LinkedImage
  | .linuxProbe => Crypto.Kzg.CellChallenge.X86_64.linuxProbe
  | .linuxRunner => Crypto.Kzg.CellChallenge.X86_64.linuxRunner
  | .windowsProbe => Crypto.Kzg.CellChallenge.X86_64.windowsProbe
  | .windowsRunner => Crypto.Kzg.CellChallenge.X86_64.windowsRunner
  | .macosProbe => Crypto.Kzg.CellChallenge.X86_64.macosProbe

def routine (image : Image) : Routine := ⟨0, image.linked.code.data⟩

/-- The additional scalar form is register IMUL with a signed immediate. -/
private def decodeMultiplier (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  let opcode ← byte bytes
  guard (opcode = 0x6b ∨ opcode = 0x69)
  let field ← fields bytes (rex - 0x40)
  let .reg source extended := field.rm | failure
  return .imulr .q field.r (.reg source extended) (some (← immediate bytes (if opcode = 0x6b then 1 else 4)))

def decodeBytes (bytes : Array UInt8) (off : Nat) : Option Instr := do
  if let some decoded := Crypto.HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ off then return decoded
  let (op, endOffset) ← (decodeMultiplier bytes).run off
  guard (off < endOffset ∧ endOffset - off ≤ 15)
  return ⟨op, endOffset - off⟩

def decodeAt (image : Image) : Nat → Option Instr := decodeBytes image.linked.code.data

def decodeSite (image : Image) (off : Nat) : Option (Nat × Flow) := do
  let i ← decodeAt image off
  let target (d : Val) : Int := (off : Int) + i.len + d.toInt
  let flow ← match i.op with
    | .jmp (.rel d) => some (.jump (target d))
    | .jcc _ d => some (.branch (target d))
    | .call (.rel d) => some (.call (target d))
    | .ret => some .ret
    | .repstrop .. => some .repeat
    | .mov .. | .lea .. | .push .. | .pop .. | .bin .. | .bswap .. | .shift .. | .imulr .. => some .next
    | _ => none
  return (i.len, flow)

theorem exact_layout (image : Image) :
    checkedLayout (routine image) (decodeSite image)
      [(268, image.linked.shaOffset), (279, image.linked.digestOffset)] 298 = true := by
  cases image <;> decide +kernel

theorem copy_sites (image : Image) :
    decodeSite image 171 = some (2, .repeat) ∧
    decodeSite image 236 = some (2, .repeat) ∧
    decodeSite image 251 = some (2, .repeat) := by
  cases image <;> decide +kernel

end Crypto.Kzg.CellChallenge.X86_64
