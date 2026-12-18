import Proofs.BlsHashToG2Point.ARMDispatch
import Proofs.BlsHashToG2Point.ARMCapture
import Proofs.BlsHashToG2Point.ARMHeader
import Proofs.BlsHashToG2Point.ARMStatusBranch
import Proofs.BlsHashToG2Point.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Wrapper

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

theorem capture_checked :
    checkStraightLine (routineImage arm64Instructions) 0 capture = true := by
  decide +kernel

theorem header_checked :
    checkStraightLine (routineImage arm64Instructions) 36 header = true := by
  decide +kernel

theorem branch_checked (second : Bool) :
    checkStraightLine (routineImage arm64Instructions) (statusOffset second) [statusBranch second] = true := by
  cases second <;> decide +kernel

theorem status_checked :
    checkStraightLine (routineImage arm64Instructions) 216 [statusCode] = true := by
  decide +kernel

theorem finish_checked :
    checkStraightLine (routineImage arm64Instructions) 220 finish = true := by
  decide +kernel

#print axioms capture_checked
#print axioms header_checked
#print axioms branch_checked
#print axioms status_checked
#print axioms finish_checked

end Crypto.BlsHashToG2Point.ARM64.Wrapper
