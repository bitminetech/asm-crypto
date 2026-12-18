import Proofs.BlsMillerDouble.ARMCapture
import Proofs.BlsMiller.Stack

set_option autoImplicit false

namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Geometry Extents)
open Crypto.Baseline (Region)

def stackRegion (s : Arm64.State) : Region := ⟨s.sp - 1248#64, 1248⟩

theorem stack_exact (s : Arm64.State) : (locations s).stack 864 = stackRegion s := rfl

theorem geometry (s : Arm64.State) : Geometry (locations s) 864 := by
  refine ⟨?_, ?_, ?_⟩
  · change s.sp - 864#64 = s.sp - 1248#64 + 384#64
    bv_omega
  · change 768 ≤ 864
    decide
  · change 0 < 384
    decide

theorem layout_valid {s : Arm64.State} (extents : Extents (locations s) 864) : (locations s).Valid :=
  (geometry s).valid extents

#print axioms stack_exact
#print axioms geometry
#print axioms layout_valid

end Crypto.BlsMillerDouble.ARM64
