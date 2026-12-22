import Proofs.Secp256k1Sign.ARMExitReplay

namespace Crypto.Secp256k1.Sign.ARM64
open SignImage.ARM64 (instructions)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

theorem closing_checked (os) :
    checkStraightLine (routineImage (instructions os)) 1448 closing = true := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.ARM64
