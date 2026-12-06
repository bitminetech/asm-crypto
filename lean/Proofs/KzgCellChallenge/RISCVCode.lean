import Proofs.KzgCellChallenge.RISCVDecode
import Proofs.HMACSHA256.CodeLayout

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.HMACSHA256 (Flow Routine checkedLayout)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Addr)

def routine (image : Image) : Routine := ⟨0, image.linked.code.data⟩

def decodeSite (image : Image) (off : Nat) : Option (Nat × Flow) := do
  let op ← Crypto.Poly1305.RISCV64.decodeAt image.chunks off
  let target (d : Addr) : Int := (off : Int) + d.toInt
  let flow ← match op with
    | .core (.core (.jal 1#5 d)) => some (.call (target d))
    | .core (.core (.jal ..)) => none
    | .core (.core (.scalar ⟨.branch _ _ _ d, _⟩)) => some (.branch (target d))
    | .core (.core (.scalar ⟨.jump d, _⟩)) => some (.jump (target d))
    | .core (.core (.scalar ⟨.ret, _⟩)) => some .ret
    | _ => some .next
  return (op.width, flow)

theorem exact_layout (image : Image) :
    checkedLayout (routine image) (decodeSite image)
      [(534, image.linked.shaOffset), (542, image.linked.digestOffset)] 574 = true := by
  cases image <;> decide +kernel

theorem loop_sites (image : Image) :
    decodeSite image 260 = some (4, .branch 302) ∧
    decodeSite image 296 = some (2, .branch 282) ∧
    decodeSite image 300 = some (2, .jump 260) ∧
    decodeSite image 304 = some (4, .branch 530) ∧
    decodeSite image 490 = some (2, .branch 476) ∧
    decodeSite image 524 = some (2, .branch 510) ∧
    decodeSite image 528 = some (2, .jump 304) := by
  cases image <;> decide +kernel

end Crypto.Kzg.CellChallenge.RISCV64
