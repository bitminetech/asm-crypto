import Proofs.Secp256k1Verify.Sites
import Proofs.Secp256k1Sign.ARMRejected

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open VerifyImage.ARM64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def program (base : BitVec 64) : Unit → Program := fun _ => routineImage instructions base

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM Crypto.Keccak256.ARM64.decodeChunk).getD []

def destination : Child → BitVec 64
  | .lift => 800
  | .multiply => 1280
  | .affine => 3200
  | .product => 3600
  | .addition => 1648
  | .power => 3344

def site (i : Fin 13) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (i : Fin 13) : Instr :=
  .bl (destination (operation i) - BitVec.ofNat 64 (site i))

theorem transfer_checked : ∀ i : Fin 13,
    decodeAt (routineImage (instructions )) (site i) = some (transfer i) ∧ site i < 2^64 := by
  decide +kernel

end Crypto.Secp256k1.Verify.ARM64
