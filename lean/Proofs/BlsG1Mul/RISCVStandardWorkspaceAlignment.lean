import Proofs.BlsG1Mul.RISCVStandardWorkspaceRights

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

structure WorkspaceAlignment (s : CPU) : Prop where
  acc : (accumulator s).base.toNat % 8 = 0
  addend : (addend s).base.toNat % 8 = 0
  temporary : (temporary s).base.toNat % 8 = 0
  double : (doubleStack s).base.toNat % 8 = 0
  add : (addStack s).base.toNat % 8 = 0

theorem workspace_alignment (s : CPU) (sp : (s.reg 2#5).toNat % 16 = 0) :
    WorkspaceAlignment s := by
  have a : (s.reg 2#5).toNat % 8 = 0 := by omega
  have add144 : ((s.reg 2#5) + 144#64).toNat % 8 = 0 :=
    Crypto.Poly1305.RISCV64.aligned_add _ _ a (by decide)
  have add288 : ((s.reg 2#5) + 288#64).toNat % 8 = 0 :=
    Crypto.Poly1305.RISCV64.aligned_add _ _ a (by decide)
  have sub672 : ((s.reg 2#5) - 672#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have sub1504 : ((s.reg 2#5) - 1504#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  exact ⟨a, add144, add288, sub672, sub1504⟩

structure WorkspaceWindows (s : CPU) : Prop where
  accRead : Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (accumulator s) s.mem
  accWrite : Crypto.BlsG1Double.Standard.RISCV64.WriteWindow (accumulator s) s.mem
  addendRead : Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (addend s) s.mem
  addendWrite : Crypto.BlsG1Double.Standard.RISCV64.WriteWindow (addend s) s.mem
  temporaryRead : Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (temporary s) s.mem
  temporaryWrite : Crypto.BlsG1Double.Standard.RISCV64.WriteWindow (temporary s) s.mem
  doubleRead : Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (doubleStack s) s.mem
  doubleWrite : Crypto.BlsG1Double.Standard.RISCV64.WriteWindow (doubleStack s) s.mem
  addRead : Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (addStack s) s.mem
  addWrite : Crypto.BlsG1Double.Standard.RISCV64.WriteWindow (addStack s) s.mem

theorem workspace_windows (s : CPU) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) : WorkspaceWindows s := by
  have shape := workspace_shape s rights.valid
  have align := workspace_alignment s sp
  have acc := region_windows s rights _ shape.accValid (acc_inside s rights.valid) align.acc
  have addend := region_windows s rights _ shape.addendValid (addend_inside s rights.valid) align.addend
  have temp := region_windows s rights _ shape.temporaryValid (temporary_inside s rights.valid) align.temporary
  have double := region_windows s rights _ shape.doubleValid (double_stack_inside s rights.valid) align.double
  have add := region_windows s rights _ shape.addValid (add_stack_inside s rights.valid) align.add
  exact ⟨acc.1, acc.2, addend.1, addend.2, temp.1, temp.2, double.1, double.2, add.1, add.2⟩

#print axioms workspace_windows
#print axioms workspace_alignment
end Crypto.BlsG1Mul.Standard.RISCV64
