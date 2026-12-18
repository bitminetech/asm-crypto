import Proofs.BlsHashToG2.X86Gate
import Proofs.BlsHashToG2.X86Return
import Proofs.BlsHashToG2.X86Dispatch
import Proofs.BlsHashToG2.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Wrapper

set_option maxHeartbeats 16000000

def reportOffset (r : Report) := 263 + 23 * r.index
def returnOffset (r : Report) := reportOffset r + 5

theorem capture_checked (fast : Bool) : checkFragment fast 0 capture = true := by
  cases fast <;> decide +kernel

theorem gate_checked (fast : Bool) : checkFragment fast 29 gate = true := by
  cases fast <;> decide +kernel

theorem status_checked (fast : Bool) (r : Report) :
    checkFragment fast (reportOffset r) [statusOp r] = true := by
  cases fast <;> cases r <;> decide +kernel

theorem finish_checked (fast : Bool) (r : Report) :
    checkFragment fast (returnOffset r) finish = true := by
  cases fast <;> cases r <;> decide +kernel

#print axioms capture_checked
#print axioms gate_checked
#print axioms status_checked
#print axioms finish_checked

end Crypto.BlsHashToG2.X86_64.Wrapper
