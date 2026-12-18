import Proofs.BlsXmd.Code
import Proofs.HMACSHA256.ARM64Frame

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

namespace Crypto.BlsXmd.ARM64

open Crypto.HMACSHA256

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

def routine (image : Image) : Routine := ⟨0, image.artifact.instructions⟩

def outer : Routine := ⟨0, Image.linuxProbe.artifact.publicInstructions⟩

def decodeAt := Crypto.HMACSHA256.ARM64.decodeAt

def decodeSite (routine : Routine) (offset : Nat) : Option (Nat × Flow) := do
  let target (disp : BitVec 64) := routine.offset + offset + disp.toInt
  let flow ← match ← decodeAt routine offset with
    | .b d => some (.jump (target d))
    | .bCond _ d | .cbz _ _ _ d => some (.branch (target d))
    | .bl d => some (.call (target d))
    | .ret .lr => some .ret
    | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalImm .. |
      .logicalShift .. | .dataProc3 .. | .ldr .. | .str .. | .ldp .. | .stp .. |
      .bitfield .. | .condSelect .. | .adr .. => some .next
    | _ => none
  return (4, flow)

theorem placements (image : Image) :
    image.artifact.publicEntry = image.artifact.entry + 4320 ∧
    image.artifact.domainDelta = 39424 ∧
    image.artifact.publicInstructions = outer.image ∧
    image.artifact.fetchSuffix = Image.linuxProbe.artifact.fetchSuffix ∧
    image.artifact.publicSuffix = Image.linuxProbe.artifact.publicSuffix := by
  cases image <;> decide +kernel

theorem outer_layout :
    checkedEntry outer (decodeSite outer) [(96, -4320)] [124, 156, 188] = true := by decide +kernel

theorem exact_layout (image : Image) :
    checkedLayout (routine image) (decodeSite (routine image))
      [(152, image.artifact.shaDelta), (332, image.artifact.shaDelta), (432, image.artifact.shaDelta)] 592 = true := by
  cases image <;> decide +kernel

#print axioms placements
#print axioms outer_layout
#print axioms exact_layout

end Crypto.BlsXmd.ARM64
