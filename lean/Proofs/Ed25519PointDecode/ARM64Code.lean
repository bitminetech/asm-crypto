import Models.Ed25519PointDecodeImage
import Proofs.Ed25519PublicKey.ARM64PointSnapshot

namespace Crypto.Ed25519.PointDecode.ARM64

open Crypto.Poly1305.ARM64 (routineImage decodeAt)

def program := routineImage instructions

theorem decoder_supported :
    (List.range instructions.length).all (fun index => (decodeAt program (4 * index)).isSome) = true := by
  decide +kernel

end Crypto.Ed25519.PointDecode.ARM64
