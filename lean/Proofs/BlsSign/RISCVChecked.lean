import Proofs.BlsSign.RISCVGate
import Proofs.BlsSign.RISCVReturn
import Proofs.BlsSign.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Wrapper

set_option maxHeartbeats 16000000

def reportOffset (r : Report) := 110 + 32 * r.index
def returnOffset (r : Report) := reportOffset r + 2

theorem capture_checked : checkFragment 0 capture = true := by
  decide +kernel

theorem gate_checked : checkFragment 46 (gate.map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  decide +kernel

theorem status_checked (r : Report) :
    checkFragment (reportOffset r) [statusOp r] = true := by
  cases r <;> decide +kernel

theorem finish_checked (r : Report) :
    checkFragment (returnOffset r) finish = true := by
  cases r <;> decide +kernel

#print axioms capture_checked
#print axioms gate_checked
#print axioms status_checked
#print axioms finish_checked

end Crypto.BlsSign.RISCV64.Wrapper
