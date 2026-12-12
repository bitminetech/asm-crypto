import Proofs.BlsKeyValidatePoint.RISCVImage
import Proofs.BlsG1InSubgroup.RISCVStack
import Proofs.BlsG1Uncompress.RISCVCallerMemory

set_option maxRecDepth 16000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice)

def fullStack (s : CPU) : Region := ⟨s.reg 2#5 - 2768#64, 2768⟩

theorem stack_slices {initial child : CPU}
    (entered : child.reg 2#5 = initial.reg 2#5 - 272#64) :
    BlsG1InSubgroup.RISCV64.fullStack child = slice (fullStack initial) 0 2496 ∧
    BlsG1Uncompress.RISCV64.callerStack child = slice (fullStack initial) 960 1536 := by
  simp only [BlsG1InSubgroup.RISCV64.fullStack,
    BlsG1Uncompress.RISCV64.callerStack, entered, fullStack, slice]
  refine ⟨?_, ?_⟩ <;> congr 1 <;> bv_omega

#print axioms stack_slices

end Crypto.BlsKeyValidatePoint.RISCV64
