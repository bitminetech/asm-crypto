import Proofs.BlsKeyValidatePoint.X86Image
import Proofs.BlsG1InSubgroup.X86Stack
import Proofs.BlsG1Uncompress.X86CallerImage

set_option maxRecDepth 16000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice)

def fullStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 2504#64, 2512⟩

theorem stack_slices {initial child : Cpu}
    (entered : child.regs.get .rsp = initial.regs.get .rsp - 224#64) :
    BlsG1InSubgroup.X86_64.fullStack child = slice (fullStack initial) 0 2288 ∧
    BlsG1Uncompress.X86_64.callerFrame child = slice (fullStack initial) 912 1368 ∧
    BlsG1InSubgroup.X86_64.callerLink child = slice (fullStack initial) 2280 8 := by
  simp only [BlsG1InSubgroup.X86_64.fullStack, BlsG1InSubgroup.X86_64.callerLink,
    BlsG1Uncompress.X86_64.callerFrame, entered, fullStack, slice]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> bv_omega

#print axioms stack_slices

end Crypto.BlsKeyValidatePoint.X86_64
