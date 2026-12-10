import Proofs.BlsG1InSubgroup.RISCVScalarEntry
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.RISCV64 (entryStack EntryStackRights)

set_option maxRecDepth 16000

def fullStack (s : CPU) : Region := ⟨s.reg 2#5 - 2496#64, 2496⟩

def scalarOutputOffset (again : Bool) : Nat := if again then 2048 else 2192

theorem scalar_stack {original call : CPU} (position : call.reg 2#5 = original.reg 2#5 - 448#64) :
    entryStack call = slice (fullStack original) 0 2048 := by
  unfold entryStack slice fullStack
  rw [position]
  congr 1
  bv_omega

theorem scalar_output {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call) :
    pointRegion (call.reg 12#5) = slice (fullStack original) (scalarOutputOffset again) 144 := by
  have output : call.reg 12#5 = if again then s.reg 2#5 else s.reg 2#5 + 144#64 := entry.output
  unfold pointRegion slice fullStack
  rw [output, position]
  congr 1
  cases again <;> simp only [scalarOutputOffset, if_true, Bool.false_eq_true, if_false] <;> bv_omega

theorem scalar_stack_bookkeeping {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (valid : (fullStack original).Valid)
    (read : ∀ p, (fullStack original).Contains p → call.mem.canRead p 1 = true)
    (write : ∀ p, (fullStack original).Contains p → call.mem.canWrite p 1 = true) :
    EntryStackRights call ∧ (pointRegion (call.reg 12#5)).Valid ∧
      (entryStack call).Disjoint (pointRegion (call.reg 12#5)) ∧
      (∀ p, (pointRegion (call.reg 12#5)).Contains p → (fullStack original).Contains p) := by
  have callStack : call.reg 2#5 = original.reg 2#5 - 448#64 := entry.stack.trans position
  have child := scalar_stack callStack
  have output := scalar_output position entry
  have stackFit : 0 + 2048 ≤ (fullStack original).bytes := by change 2048 ≤ 2496; decide
  have outputFit : scalarOutputOffset again + 144 ≤ (fullStack original).bytes := by
    change scalarOutputOffset again + 144 ≤ 2496
    cases again <;> decide
  have order : 0 + 2048 ≤ scalarOutputOffset again := by cases again <;> decide
  have childHeld (p) (h : (entryStack call).Contains p) : (fullStack original).Contains p :=
    slice_inside _ _ _ valid stackFit (by decide) p (child ▸ h)
  exact ⟨⟨child.symm ▸ slice_valid _ _ _ valid stackFit (by decide),
      fun p h => read p (childHeld p h), fun p h => write p (childHeld p h)⟩,
    output.symm ▸ slice_valid _ _ _ valid outputFit (by decide),
    child.symm ▸ output.symm ▸ slices_disjoint _ _ _ _ _ valid order outputFit (by decide) (by decide),
    fun p h => slice_inside _ _ _ valid outputFit (by decide) p (output ▸ h)⟩

#print axioms scalar_stack_bookkeeping

end Crypto.BlsG1InSubgroup.RISCV64
