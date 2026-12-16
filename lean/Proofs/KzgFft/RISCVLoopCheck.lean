import Proofs.KzgFft.RISCVCopy
namespace Crypto.Kzg.Fft.RISCV64
set_option maxRecDepth 27000
def startAt (scale : Bool) := if scale then 270 else 168
def bodyAt (scale : Bool) := if scale then 282 else 182

set_option maxHeartbeats 42000000 in
theorem loop_check (scale : Bool) :
    Linked.checkFragment referenceImages () (startAt scale) (lead scale) = true ∧
    Linked.checkFragment referenceImages () (bodyAt scale) single = true := by
  cases scale <;> decide +kernel

end Crypto.Kzg.Fft.RISCV64
