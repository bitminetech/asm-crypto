import Proofs.BlsXmd.Code
import Proofs.Poly1305.RISCV64Code

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

namespace Crypto.BlsXmd.RISCV64

open Crypto.HMACSHA256

inductive Image where
  | linuxProbe | linuxRunner
  deriving DecidableEq

def Image.artifact : Image → Profiles.Linked
  | .linuxProbe => Profiles.linux_riscv64_probe
  | .linuxRunner => Profiles.linux_riscv64_runner

def routine (image : Image) : Routine := ⟨0, image.artifact.instructions⟩

def outer : Routine := ⟨0, Image.linuxProbe.artifact.publicInstructions⟩

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Addr)

def decodeAt (r : Routine) (offset : Nat) : Option Op := do
  let half ← r.readLittle offset 2
  let width := if half % 4 = 3 then 4 else 2
  guard (offset + width ≤ r.image.size)
  decodeChunk (r.image.extract offset (offset + width))

def decodeSite (r : Routine) (offset : Nat) : Option (Nat × Flow) := do
  let op ← decodeAt r offset
  let flow ← Crypto.Poly1305.RISCV64.flow offset op
  return (op.width, flow)

theorem placements (image : Image) :
    image.artifact.publicEntry = image.artifact.entry + 3904 ∧
    image.artifact.domainDelta = 32624 ∧
    image.artifact.publicInstructions = outer.image ∧
    image.artifact.fetchSuffix = Image.linuxProbe.artifact.fetchSuffix ∧
    image.artifact.publicSuffix = Image.linuxProbe.artifact.publicSuffix := by
  cases image <;> decide +kernel

theorem outer_layout :
    checkedEntry outer (decodeSite outer) [(82, -3904)] [114, 146, 178] = true := by decide +kernel

theorem exact_layout (image : Image) :
    checkedLayout (routine image) (decodeSite (routine image))
      [(164, image.artifact.shaDelta), (346, image.artifact.shaDelta), (450, image.artifact.shaDelta)] 602 = true := by
  cases image <;> decide +kernel

#print axioms placements
#print axioms outer_layout
#print axioms exact_layout

end Crypto.BlsXmd.RISCV64
