import Proofs.BlsG1Mul.RISCVStandardAddResources
import Proofs.BlsG1Mul.RISCVStandardDoubleResources

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def activeStack (s : CPU) : Region := ⟨s.reg 2#5 - 1504#64, 1936⟩
def accumulator (s : CPU) : Region := pointRegion (s.reg 2#5)
def addend (s : CPU) : Region := pointRegion (s.reg 2#5 + 144#64)
def temporary (s : CPU) : Region := pointRegion (s.reg 2#5 + 288#64)
def doubleStack (s : CPU) : Region := ⟨s.reg 2#5 - 672#64, 672⟩
def addStack (s : CPU) : Region := ⟨s.reg 2#5 - 1504#64, 1504⟩

theorem acc_slice (s : CPU) : accumulator s = slice (activeStack s) 1504 144 := by
  unfold accumulator pointRegion activeStack slice
  congr 1
  bv_omega

theorem addend_slice (s : CPU) : addend s = slice (activeStack s) 1648 144 := by
  unfold addend pointRegion activeStack slice
  congr 1
  bv_omega

theorem temporary_slice (s : CPU) : temporary s = slice (activeStack s) 1792 144 := by
  unfold temporary pointRegion activeStack slice
  congr 1
  bv_omega

theorem double_stack_slice (s : CPU) : doubleStack s = slice (activeStack s) 832 672 := by
  unfold doubleStack activeStack slice
  congr 1
  bv_omega

theorem add_stack_slice (s : CPU) : addStack s = slice (activeStack s) 0 1504 := by
  unfold addStack activeStack slice
  congr 1
  bv_omega

structure WorkspaceShape (s : CPU) : Prop where
  accValid : (accumulator s).Valid
  addendValid : (addend s).Valid
  temporaryValid : (temporary s).Valid
  doubleValid : (doubleStack s).Valid
  addValid : (addStack s).Valid
  doubleAcc : (doubleStack s).Disjoint (accumulator s)
  doubleTemporary : (doubleStack s).Disjoint (temporary s)
  addAcc : (addStack s).Disjoint (accumulator s)
  addAddend : (addStack s).Disjoint (addend s)
  addTemporary : (addStack s).Disjoint (temporary s)
  accAddend : (accumulator s).Disjoint (addend s)
  accTemporary : (accumulator s).Disjoint (temporary s)
  addendTemporary : (addend s).Disjoint (temporary s)

theorem workspace_shape (s : CPU) (valid : (activeStack s).Valid) : WorkspaceShape s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [acc_slice]; exact slice_valid _ _ _ valid (by change _ ≤ 1936; decide) (by decide)
  · rw [addend_slice]; exact slice_valid _ _ _ valid (by change _ ≤ 1936; decide) (by decide)
  · rw [temporary_slice]; exact slice_valid _ _ _ valid (by change _ ≤ 1936; decide) (by decide)
  · rw [double_stack_slice]; exact slice_valid _ _ _ valid (by change _ ≤ 1936; decide) (by decide)
  · rw [add_stack_slice]; exact slice_valid _ _ _ valid (by change _ ≤ 1936; decide) (by decide)
  · rw [double_stack_slice, acc_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [double_stack_slice, temporary_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [add_stack_slice, acc_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [add_stack_slice, addend_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [add_stack_slice, temporary_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [acc_slice, addend_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [acc_slice, temporary_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)
  · rw [addend_slice, temporary_slice]; exact slices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1936; decide) (by decide) (by decide)

#print axioms workspace_shape
end Crypto.BlsG1Mul.Standard.RISCV64
