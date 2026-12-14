import Models.KzgChallengeImage
import Proofs.HMACSHA256.X86Repeat

namespace Crypto.Kzg.Challenge.X86_64

open Crypto.HMACSHA256
open X86

def routine (image : LinkedImage) : Routine := ⟨0, image.code.data⟩

inductive Image where
  | linuxProbe | linuxRunner | linuxShaProbe | linuxShaRunner | windowsProbe | windowsRunner | windowsShaProbe | windowsShaRunner | macosProbe | macosShaProbe
  deriving DecidableEq

def Image.linked : Image → LinkedImage
  | .linuxProbe => Profiles.linux_x86_64_probe.image
  | .linuxRunner => Profiles.linux_x86_64_runner.image
  | .linuxShaProbe => Profiles.linux_x86_64_sha_probe.image
  | .linuxShaRunner => Profiles.linux_x86_64_sha_runner.image
  | .windowsProbe => Profiles.windows_x86_64_probe.image
  | .windowsRunner => Profiles.windows_x86_64_runner.image
  | .windowsShaProbe => Profiles.windows_x86_64_sha_probe.image
  | .windowsShaRunner => Profiles.windows_x86_64_sha_runner.image
  | .macosProbe => Profiles.macos_x86_64_probe.image
  | .macosShaProbe => Profiles.macos_x86_64_sha_probe.image

def decodeAt (image : LinkedImage) (offset : Nat) : Option Instr :=
  Crypto.HMACSHA256.X86_64.decodeAt (routine image) offset

theorem exact_layout (image : Image) :
    checkedLayout (routine image.linked) (Crypto.HMACSHA256.X86_64.decodeSite (routine image.linked))
      [(shaCallOffset, image.linked.shaOffset), (157, image.linked.digestOffset)] 183 = true := by
  cases image <;> decide +kernel

theorem copy_sites (image : Image) :
    decodeAt image.linked 120 = some Crypto.HMACSHA256.X86_64.copyByte ∧
      decodeAt image.linked 130 = some Crypto.HMACSHA256.X86_64.copyByte := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.X86_64
