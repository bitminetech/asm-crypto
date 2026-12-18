import Proofs.BlsHashToG2Point.RISCVDispatch
import Proofs.BlsHashToG2Point.RISCVCapture
import Proofs.BlsHashToG2Point.RISCVHeader
import Proofs.BlsHashToG2Point.RISCVStatusBranch
import Proofs.BlsHashToG2Point.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Wrapper

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

theorem capture_checked :
    checkFragment 0 capture = true := by
  decide +kernel

theorem header_checked :
    checkFragment 32 (header.map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  decide +kernel

theorem branch_checked (second : Bool) :
    checkFragment (if second then 152 else 138) (rootCheck second) = true := by
  cases second <;> decide +kernel

theorem status_checked :
    checkFragment 208 [statusOp] = true := by
  decide +kernel

theorem finish_checked :
    checkFragment 210 finish = true := by
  decide +kernel

#print axioms capture_checked
#print axioms header_checked
#print axioms branch_checked
#print axioms status_checked
#print axioms finish_checked

end Crypto.BlsHashToG2Point.RISCV64.Wrapper
