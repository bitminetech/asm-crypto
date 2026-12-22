import Proofs.P256Verify.Sites
import Proofs.P256Sign.ARMRejected

namespace Crypto.P256.Verify.ARM64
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
  | .multiply => 1312
  | .affine => 3744
  | .product => 4144
  | .addition => 1680
  | .power => 3888

def site (i : Fin 13) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (i : Fin 13) : Instr :=
  .bl (destination (operation i) - BitVec.ofNat 64 (site i))

theorem transfer_checked : ∀ i : Fin 13,
    decodeAt (routineImage (instructions )) (site i) = some (transfer i) ∧ site i < 2^64 := by
  decide +kernel

end Crypto.P256.Verify.ARM64
