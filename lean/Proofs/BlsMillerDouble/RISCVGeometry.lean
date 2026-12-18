import Proofs.BlsMillerDouble.RISCVCapture
import Proofs.BlsMiller.Stack

set_option autoImplicit false

namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Geometry Extents)
open Crypto.Baseline (Region)

def stackRegion (s : Crypto.RISCV64.CPU) : Region := ⟨s.reg 2 - 1200#64, 1200⟩

theorem stack_exact (s : Crypto.RISCV64.CPU) : (locations s).stack 816 = stackRegion s := rfl

theorem geometry (s : Crypto.RISCV64.CPU) : Geometry (locations s) 816 := by
  refine ⟨?_, ?_, ?_⟩
  · change s.reg 2 - 816#64 = s.reg 2 - 1200#64 + 384#64
    bv_omega
  · change 768 ≤ 816
    decide
  · change 0 < 384
    decide

theorem layout_valid {s : Crypto.RISCV64.CPU} (extents : Extents (locations s) 816) : (locations s).Valid :=
  (geometry s).valid extents

#print axioms stack_exact
#print axioms geometry
#print axioms layout_valid

end Crypto.BlsMillerDouble.RISCV64
