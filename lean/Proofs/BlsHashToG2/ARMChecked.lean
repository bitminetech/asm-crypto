import Proofs.BlsHashToG2.ARMGate
import Proofs.BlsHashToG2.ARMReturn
import Proofs.BlsHashToG2.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Wrapper

open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)


set_option maxHeartbeats 16000000

def reportOffset (r : Report) := 252 + 36 * r.index
def returnOffset (r : Report) := reportOffset r + 4

theorem capture_checked : checkStraightLine (routineImage arm64Instructions) 0 capture = true := by
  decide +kernel

theorem gate_checked : checkStraightLine (routineImage arm64Instructions) 48 gate = true := by
  decide +kernel

theorem status_checked (r : Report) :
    checkStraightLine (routineImage arm64Instructions) (reportOffset r) [statusCode r] = true := by
  cases r <;> decide +kernel

theorem finish_checked (r : Report) :
    checkStraightLine (routineImage arm64Instructions) (returnOffset r) finish = true := by
  cases r <;> decide +kernel

#print axioms capture_checked
#print axioms gate_checked
#print axioms status_checked
#print axioms finish_checked

end Crypto.BlsHashToG2.ARM64.Wrapper
