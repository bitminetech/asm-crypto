import Models.KzgChallengeImage
import Proofs.Poly1305.RISCV64Code

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.HMACSHA256 (Flow Routine checkedLayout)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Addr Reg)

def routine (image : LinkedImage) : Routine := ⟨0, image.code.data⟩

def decodeAt (image : LinkedImage) (offset : Nat) : Option Op := do
  let half ← (routine image).readLittle offset 2
  let width := if half % 4 = 3 then 4 else 2
  guard (offset + width ≤ image.code.size)
  decodeChunk (image.code.data.extract offset (offset + width))

def decodeSite (image : LinkedImage) (offset : Nat) : Option (Nat × Flow) := do
  let op ← decodeAt image offset
  let target (d : Addr) : Int := (offset : Int) + d.toInt
  let flow ← match op with
    | .core (.core (.jal 1#5 d)) => some (.call (target d))
    | .core (.core (.jal ..)) => none
    | .core (.core (.scalar ⟨.branch _ _ _ d, _⟩)) => some (.branch (target d))
    | .core (.core (.scalar ⟨.jump d, _⟩)) => some (.jump (target d))
    | .core (.core (.scalar ⟨.ret, _⟩)) => some .ret
    | _ => some .next
  return (op.width, flow)

inductive Image where
  | linuxProbe | linuxRunner
  deriving DecidableEq

def Image.linked : Image → LinkedImage
  | .linuxProbe => Crypto.Kzg.Challenge.RISCV64.linuxProbe
  | .linuxRunner => Crypto.Kzg.Challenge.RISCV64.linuxRunner

theorem exact_layout (image : Image) :
    checkedLayout (routine image.linked) (decodeSite image.linked)
      [(shaCallOffset, image.linked.shaOffset), (182, image.linked.digestOffset)] 214 = true := by
  cases image <;> decide +kernel

theorem copy_sites (image : Image) :
    decodeSite image.linked 126 = some (2, .branch 112) ∧
      decodeSite image.linked 148 = some (2, .branch 134) := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.RISCV64
