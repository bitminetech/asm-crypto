import Proofs.P256Sign.ARMExitReplay

namespace Crypto.P256.Sign.ARM64
open SignImage.ARM64 (instructions)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

theorem closing_checked (os) :
    checkStraightLine (routineImage (instructions os)) 1400 closing = true := by
  cases os <;> decide +kernel

end Crypto.P256.Sign.ARM64
