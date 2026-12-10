import Proofs.BlsG1Mul.RISCVStandardGroupChildren

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_exclusive_inside (s : CPU) (valid : (activeStack s).Valid)
    (output : s.reg 11#5 = s.reg 2#5 + 288#64) :
    ∀ p, (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s).exclusive p →
      (activeStack s).Contains p := by
  intro p inside
  change (pointRegion (s.reg 11#5)).Contains p ∨
    (Crypto.BlsG1Double.Standard.RISCV64.stackRegion s).Contains p at inside
  rcases inside with dst | stack
  · rw [output] at dst
    exact temporary_inside s valid p dst
  · exact double_stack_inside s valid p stack

theorem add_exclusive_inside (s : CPU) (valid : (activeStack s).Valid)
    (output : s.reg 12#5 = s.reg 2#5) :
    ∀ p, (Crypto.BlsG1Add.Standard.RISCV64.scopeAt s).exclusive p →
      (activeStack s).Contains p := by
  intro p inside
  change (pointRegion (s.reg 12#5)).Contains p ∨
    (Crypto.BlsG1Add.Standard.RISCV64.stackRegion s).Contains p at inside
  rcases inside with dst | stack
  · rw [output] at dst
    exact acc_inside s valid p dst
  · exact add_stack_inside s valid p stack

theorem double_frame_workspace (s out : CPU) (valid : (activeStack s).Valid)
    (output : s.reg 11#5 = s.reg 2#5 + 288#64)
    (frame : ∀ p, ¬(Crypto.BlsG1Double.Standard.RISCV64.scopeAt s).exclusive p →
      out.mem.cells p = s.mem.cells p) :
    ∀ p, ¬(activeStack s).Contains p → out.mem.cells p = s.mem.cells p := by
  intro p outside
  exact frame p (fun hit => outside (double_exclusive_inside s valid output p hit))

theorem add_frame_workspace (s out : CPU) (valid : (activeStack s).Valid)
    (output : s.reg 12#5 = s.reg 2#5)
    (frame : ∀ p, ¬(Crypto.BlsG1Add.Standard.RISCV64.scopeAt s).exclusive p →
      out.mem.cells p = s.mem.cells p) :
    ∀ p, ¬(activeStack s).Contains p → out.mem.cells p = s.mem.cells p := by
  intro p outside
  exact frame p (fun hit => outside (add_exclusive_inside s valid output p hit))

#print axioms double_frame_workspace
#print axioms add_frame_workspace
end Crypto.BlsG1Mul.Standard.RISCV64
