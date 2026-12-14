import Models.KzgCellChallengeImage
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Kzg.CellChallenge.ARM64

open Crypto.HMACSHA256
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Arm64 (Instr)

inductive Image where
  | linuxProbe | linuxRunner | linuxShaProbe | linuxShaRunner | windowsProbe | windowsRunner | windowsShaProbe | windowsShaRunner | macosProbe | macosShaProbe
  deriving DecidableEq

def Image.artifact : Image → Profiles.Linked
  | .linuxProbe => Profiles.linux_arm64_probe
  | .linuxRunner => Profiles.linux_arm64_runner
  | .linuxShaProbe => Profiles.linux_arm64_sha_probe
  | .linuxShaRunner => Profiles.linux_arm64_sha_runner
  | .windowsProbe => Profiles.windows_arm64_probe
  | .windowsRunner => Profiles.windows_arm64_runner
  | .windowsShaProbe => Profiles.windows_arm64_sha_probe
  | .windowsShaRunner => Profiles.windows_arm64_sha_runner
  | .macosProbe => Profiles.macos_arm64_probe
  | .macosShaProbe => Profiles.macos_arm64_sha_probe

def Image.linked (image : Image) : LinkedImage := image.artifact.body

def routine (image : Image) : Routine := ⟨0, image.linked.code.data⟩

def decodeAt (image : Image) : Nat → Option Instr :=
  Crypto.HMACSHA256.ARM64.decodeAt (routine image)

def decodeSite (image : Image) (off : Nat) : Option (Nat × Flow) := do
  let target (d : BitVec 64) : Int := (off : Int) + d.toInt
  let op ← Crypto.HMACSHA256.ARM64.decodeAt ⟨0, image.artifact.instructions⟩ off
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
    checkedLayout ⟨0, image.artifact.instructions⟩ (decodeSite image)
      [(368, image.artifact.shaDelta), (380, image.artifact.digestDelta)] 408 = true := by
  cases image <;> decide +kernel

theorem wrapper_frames (image : Image) :
    ((List.range 7).mapM fun i => Crypto.HMACSHA256.ARM64.decodeAt ⟨0, image.artifact.instructions⟩ (4 * i)) = some (saveCode 96) ∧
    decodeRange image 320 7 = some (restoreCode 96) := by
  cases image <;> decide +kernel

theorem loop_branches (image : Image) :
    decodeSite image 196 = some (4, .branch 244) ∧
    decodeSite image 240 = some (4, .jump 192) ∧
    decodeSite image 252 = some (4, .branch 360) ∧
    decodeSite image 308 = some (4, .branch 296) ∧
    decodeSite image 356 = some (4, .jump 248) := by
  cases image <;> decide +kernel

end Crypto.Kzg.CellChallenge.ARM64
