import Proofs.P256Sign.Sites
import Proofs.P256Sign.ARMRejected

namespace Crypto.P256.Sign.ARM64
open Arm64
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open SignImage.ARM64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination (os : SignImage.ARM64.System) : Child → BitVec 64
  | .mac => match os with | .linux => -18336#64 | .windows => -3488#64 | .macos => -1824#64
  | .multiply => 2768
  | .affine => 5200
  | .product => 5600
  | .sum => 6496
  | .power => 5344

def site (i : Fin 16) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (os : SignImage.ARM64.System) (i : Fin 16) : Instr :=
  .bl (destination os (armX86Operation i) - BitVec.ofNat 64 (site i))

theorem transfer_checked (os) : ∀ i : Fin 16,
    decodeAt (routineImage (instructions os)) (site i) = some (transfer os i) ∧ site i < 2^64 := by
  cases os <;> decide +kernel

end Crypto.P256.Sign.ARM64
