import Proofs.Ed25519Verify.ARM64Image
import Proofs.Ed25519Sign.ARM64Stages

namespace Crypto.Ed25519.Verify.ARM64

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt callerEnter callerLeave)

def program := routineImage image

theorem all_decode :
    (List.range image.length).all (fun index => (decodeAt program (4 * index)).isSome) = true := by
  decide +kernel

theorem frame_decodes :
    checkStraightLine program 0 (callerEnter 608#12) = true ∧
    checkStraightLine program 384 (callerLeave 608#12) = true := by
  decide +kernel

end Crypto.Ed25519.Verify.ARM64
