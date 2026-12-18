import Proofs.BlsMillerAdd.RISCVCapture
import Proofs.BlsMiller.Stack

set_option autoImplicit false

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMiller (Geometry Extents)
open Crypto.Baseline (Region)

def stackRegion (s : Crypto.RISCV64.CPU) : Region := ⟨s.reg 2 - 2784#64, 2784⟩

theorem stack_exact (s : Crypto.RISCV64.CPU) : (locations s).stack 720 = stackRegion s := rfl

theorem geometry (s : Crypto.RISCV64.CPU) : Geometry (locations s) 720 := by
  refine ⟨?_, ?_, ?_⟩
  · change s.reg 2 - 720#64 = s.reg 2 - 2784#64 + 2064#64
    bv_omega
  · change 672 ≤ 720
    decide
  · change 0 < 2064
    decide

theorem layout_valid {s : Crypto.RISCV64.CPU} (extents : Extents (locations s) 720) : (locations s).Valid :=
  (geometry s).valid extents

#print axioms stack_exact
#print axioms geometry
#print axioms layout_valid

end Crypto.BlsMillerAdd.RISCV64
