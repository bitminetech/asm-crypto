import Proofs.BlsHashToG2Point.X86Dispatch
import Proofs.BlsHashToG2Point.X86Capture
import Proofs.BlsHashToG2Point.X86Header
import Proofs.BlsHashToG2Point.X86StatusBranch
import Proofs.BlsHashToG2Point.X86Return
import Proofs.BlsHashToG2Point.X86ArgumentReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Wrapper

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

theorem capture_checked (fast : Bool) :
    checkFragment fast 0 capture = true := by
  cases fast <;> decide +kernel

theorem header_checked (fast : Bool) :
    checkFragment fast 20 header = true := by
  cases fast <;> decide +kernel

theorem branch_checked (fast : Bool) (second : Bool) :
    checkFragment fast (if second then 181 else 157) (rootCheck second) = true := by
  cases fast <;> cases second <;> decide +kernel

theorem status_checked (fast : Bool) :
    checkFragment fast 273 [statusOp] = true := by
  cases fast <;> decide +kernel

theorem finish_checked (fast : Bool) :
    checkFragment fast 278 finish = true := by
  cases fast <;> decide +kernel

#print axioms capture_checked
#print axioms header_checked
#print axioms branch_checked
#print axioms status_checked
#print axioms finish_checked

end Crypto.BlsHashToG2Point.X86_64.Wrapper
