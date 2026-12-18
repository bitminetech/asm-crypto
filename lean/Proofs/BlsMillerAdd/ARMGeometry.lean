import Proofs.BlsMillerAdd.ARMCapture
import Proofs.BlsMiller.Stack

set_option autoImplicit false

namespace Crypto.BlsMillerAdd.ARM64

open Crypto.BlsMiller (Geometry Extents)
open Crypto.Baseline (Region)

def stackRegion (s : Arm64.State) : Region := ⟨s.sp - 2816#64, 2816⟩

theorem stack_exact (s : Arm64.State) : (locations s).stack 768 = stackRegion s := rfl

theorem geometry (s : Arm64.State) : Geometry (locations s) 768 := by
  refine ⟨?_, ?_, ?_⟩
  · change s.sp - 768#64 = s.sp - 2816#64 + 2048#64
    bv_omega
  · change 672 ≤ 768
    decide
  · change 0 < 2048
    decide

theorem layout_valid {s : Arm64.State} (extents : Extents (locations s) 768) : (locations s).Valid :=
  (geometry s).valid extents

#print axioms stack_exact
#print axioms geometry
#print axioms layout_valid

end Crypto.BlsMillerAdd.ARM64
