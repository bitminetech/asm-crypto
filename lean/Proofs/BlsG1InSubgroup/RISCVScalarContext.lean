import Proofs.BlsG1InSubgroup.RISCVParentGrants
import Proofs.BlsG1InSubgroup.RISCVScalarCompare

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.RISCV64 (entryStack)
open Crypto.BlsFp12Conjugate (slice_inside slices_disjoint)

theorem FieldContext.after_scalar {base : Addr} {original s child out : CPU} {again : Bool}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {m n : Machine}
    {events : List (List Access)}
    (context : FieldContext base original s env m)
    (run : MixedRun env tick m s events n out)
    (entry : ScalarEntry again base s child)
    (sp : out.reg 2#5 = s.reg 2#5) (point : out.reg 9#5 = s.reg 9#5)
    (frame : ∀ a, (scopeAt base original).protected a → ¬(entryStack child).Contains a →
      ¬(pointRegion (child.reg 12#5)).Contains a → out.mem.cells a = s.mem.cells a)
    (system : SystemRegistersAgree m n) (state : StateAgrees n out) :
    FieldContext base original out env n := by
  have valid := context.memory.stackValid
  have pos := context.memory.stackPosition
  apply context.after_frame (scalar_frame_outside_stack pos valid entry frame)
    ?_ (run.field_caller context.memory sp point) system state
  apply context.saved.preserved valid
  intro a inside
  rw [saved_slice] at inside
  apply frame a (.inr (.inl (slice_inside _ _ _ valid (by simp [fullStack]) (by decide) a inside)))
  · intro hit
    rw [scalar_stack (entry.stack.trans pos)] at hit
    exact slices_disjoint _ 0 2048 2384 112 valid (by decide)
      (by simp [fullStack]) (by decide) (by decide) a ⟨hit,inside⟩
  · intro hit
    rw [scalar_output pos entry] at hit
    have before : scalarOutputOffset again + 144 ≤ 2384 := by cases again <;> decide
    exact slices_disjoint _ _ 144 2384 112 valid before
      (by simp [fullStack]) (by decide) (by decide) a ⟨hit,inside⟩

#print axioms FieldContext.after_scalar

end Crypto.BlsG1InSubgroup.RISCV64
