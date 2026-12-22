import Proofs.Secp256k1Sign.Sites
import Proofs.Secp256k1Sign.ARMRejected

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open SignImage.ARM64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination (os : SignImage.ARM64.System) : Child → BitVec 64
  | .mac => match os with | .linux => -6768#64 | .windows => -11344#64 | .macos => -2000#64
  | .multiply => 2784
  | .affine => 4704
  | .product => 5104
  | .sum => 6000
  | .power => 4848

def site (i : Fin 16) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (os : SignImage.ARM64.System) (i : Fin 16) : Instr :=
  .bl (destination os (armX86Operation i) - BitVec.ofNat 64 (site i))

theorem transfer_checked (os) : ∀ i : Fin 16,
    decodeAt (routineImage (instructions os)) (site i) = some (transfer os i) ∧ site i < 2^64 := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.ARM64
