import Models.KzgCellChallengeImage
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Kzg.CellChallenge.ARM64

open Crypto.HMACSHA256
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Arm64 (Instr)

inductive Image where
  | linuxProbe | linuxRunner | windowsProbe | windowsRunner | macosProbe
  deriving DecidableEq

def Image.linked : Image → LinkedImage
  | .linuxProbe => Crypto.Kzg.CellChallenge.ARM64.linuxProbe
  | .linuxRunner => Crypto.Kzg.CellChallenge.ARM64.linuxRunner
  | .windowsProbe => Crypto.Kzg.CellChallenge.ARM64.windowsProbe
  | .windowsRunner => Crypto.Kzg.CellChallenge.ARM64.windowsRunner
  | .macosProbe => Crypto.Kzg.CellChallenge.ARM64.macosProbe

def routine (image : Image) : Routine := ⟨0, image.linked.code.data⟩

def decodeAt (image : Image) : Nat → Option Instr :=
  Crypto.HMACSHA256.ARM64.decodeAt (routine image)

def decodeSite (image : Image) (off : Nat) : Option (Nat × Flow) := do
  let target (d : BitVec 64) : Int := (off : Int) + d.toInt
  let op ← decodeAt image off
  let flow ← match op with
    | .b d => some (.jump (target d))
    | .bCond _ d => some (.branch (target d))
    | .bl d => some (.call (target d))
    | .ret .lr => some .ret
    | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .dataProc1 .. |
      .dataProc3 .. | .ldr .. | .str .. | .ldp .. | .stp .. | .adr .. => some .next
    | _ => none
  return (4, flow)

def decodeRange (image : Image) (start count : Nat) : Option (List Instr) :=
  (List.range count).mapM fun i => decodeAt image (start + 4 * i)

theorem exact_layout (image : Image) :
    checkedLayout (routine image) (decodeSite image)
      [(304, image.linked.shaOffset), (316, image.linked.digestOffset)] 344 = true := by
  cases image <;> decide +kernel

theorem wrapper_frames (image : Image) :
    decodeRange image 0 7 = some (saveCode 96) ∧
    decodeRange image 320 7 = some (restoreCode 96) := by
  cases image <;> decide +kernel

theorem loop_branches (image : Image) :
    decodeSite image 132 = some (4, .branch 180) ∧
    decodeSite image 176 = some (4, .jump 128) ∧
    decodeSite image 188 = some (4, .branch 296) ∧
    decodeSite image 244 = some (4, .branch 232) ∧
    decodeSite image 292 = some (4, .jump 184) := by
  cases image <;> decide +kernel

end Crypto.Kzg.CellChallenge.ARM64
