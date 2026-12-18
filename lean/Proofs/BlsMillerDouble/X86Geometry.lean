import Proofs.BlsMillerDouble.X86Capture
import Proofs.BlsMiller.Stack

set_option autoImplicit false

namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMiller (Geometry Extents)
open Crypto.Baseline (Region)

def stackRegion (s : X86.Cpu) : Region := ⟨s.regs.get .rsp - 1144#64, 1144⟩

theorem stack_exact (s : X86.Cpu) : (locations s).stack 824 = stackRegion s := rfl

theorem geometry (s : X86.Cpu) : Geometry (locations s) 824 := by
  refine ⟨?_, ?_, ?_⟩
  · change s.regs.get .rsp - 824#64 = s.regs.get .rsp - 1144#64 + 320#64
    bv_omega
  · change 768 ≤ 824
    decide
  · change 0 < 320
    decide

theorem layout_valid {s : X86.Cpu} (extents : Extents (locations s) 824) : (locations s).Valid :=
  (geometry s).valid extents

#print axioms stack_exact
#print axioms geometry
#print axioms layout_valid

end Crypto.BlsMillerDouble.X86_64
