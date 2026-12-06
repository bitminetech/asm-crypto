import Models.KzgChallengeImage
import Proofs.HMACSHA256.X86Repeat

namespace Crypto.Kzg.Challenge.X86_64

open Crypto.HMACSHA256
open X86

def routine (image : LinkedImage) : Routine := ⟨0, image.code.data⟩

inductive Image where
  | linuxProbe | linuxRunner | windowsProbe | windowsRunner | macosProbe
  deriving DecidableEq

def Image.linked : Image → LinkedImage
  | .linuxProbe => Crypto.Kzg.Challenge.X86_64.linuxProbe
  | .linuxRunner => Crypto.Kzg.Challenge.X86_64.linuxRunner
  | .windowsProbe => Crypto.Kzg.Challenge.X86_64.windowsProbe
  | .windowsRunner => Crypto.Kzg.Challenge.X86_64.windowsRunner
  | .macosProbe => Crypto.Kzg.Challenge.X86_64.macosProbe

def decodeAt (image : LinkedImage) (offset : Nat) : Option Instr :=
  Crypto.HMACSHA256.X86_64.decodeAt (routine image) offset

theorem exact_layout (image : Image) :
    checkedLayout (routine image.linked) (Crypto.HMACSHA256.X86_64.decodeSite (routine image.linked))
      [(shaCallOffset, image.linked.shaOffset), (143, image.linked.digestOffset)] 162 = true := by
  cases image <;> decide +kernel

theorem copy_sites (image : Image) :
    decodeAt image.linked 106 = some Crypto.HMACSHA256.X86_64.copyByte ∧
      decodeAt image.linked 116 = some Crypto.HMACSHA256.X86_64.copyByte := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.X86_64
