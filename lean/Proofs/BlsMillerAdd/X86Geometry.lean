import Proofs.BlsMillerAdd.X86Capture
import Proofs.BlsMiller.Stack

set_option autoImplicit false

namespace Crypto.BlsMillerAdd.X86_64

open Crypto.BlsMiller (Geometry Extents)
open Crypto.Baseline (Region)

def stackRegion (s : X86.Cpu) : Region := ⟨s.regs.get .rsp - 2712#64, 2712⟩

theorem stack_exact (s : X86.Cpu) : (locations s).stack 728 = stackRegion s := rfl

theorem geometry (s : X86.Cpu) : Geometry (locations s) 728 := by
  refine ⟨?_, ?_, ?_⟩
  · change s.regs.get .rsp - 728#64 = s.regs.get .rsp - 2712#64 + 1984#64
    bv_omega
  · change 672 ≤ 728
    decide
  · change 0 < 1984
    decide

theorem layout_valid {s : X86.Cpu} (extents : Extents (locations s) 728) : (locations s).Valid :=
  (geometry s).valid extents

#print axioms stack_exact
#print axioms geometry
#print axioms layout_valid

end Crypto.BlsMillerAdd.X86_64
