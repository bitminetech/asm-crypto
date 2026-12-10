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

theorem scalar_point_regions {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (valid : (fullStack original).Valid)
    (sourceValid : (pointRegion (s.reg 9#5)).Valid)
    (sourceApart : (pointRegion (s.reg 9#5)).Disjoint (fullStack original)) :
    (pointRegion (call.reg 10#5)).Valid ∧
      (pointRegion (call.reg 10#5)).Disjoint (entryStack call) ∧
      (pointRegion (call.reg 10#5)).Disjoint (pointRegion (call.reg 12#5)) := by
  have callStack : call.reg 2#5 = original.reg 2#5 - 448#64 := entry.stack.trans position
  rw [scalar_stack callStack,scalar_output position entry]
  cases again
  · have source : call.reg 10#5 = s.reg 9#5 := entry.point
    rw [source]
    refine ⟨sourceValid,?_,?_⟩
    · intro addr both
      exact sourceApart addr ⟨both.1,
        slice_inside _ _ _ valid (by simp [fullStack]) (by decide) addr both.2⟩
    · intro addr both
      exact sourceApart addr ⟨both.1,
        slice_inside _ _ _ valid (by simp [fullStack, scalarOutputOffset]) (by decide) addr both.2⟩
  · have source : call.reg 10#5 = s.reg 2#5 + 144#64 := entry.point
    have point : pointRegion (call.reg 10#5) = slice (fullStack original) 2192 144 := by
      unfold pointRegion slice fullStack
      rw [source,position]
      congr 1
      bv_omega
    rw [point]
    refine ⟨slice_valid _ _ _ valid (by simp [fullStack]) (by decide),?_,?_⟩
    · intro addr both
      exact slices_disjoint _ _ _ _ _ valid (by decide) (by simp [fullStack]) (by decide) (by decide) addr
        ⟨both.2,both.1⟩
    · intro addr both
      exact slices_disjoint _ _ _ _ _ valid (by decide) (by simp [fullStack]) (by decide) (by decide) addr
        ⟨both.2,both.1⟩

theorem scalar_point_read {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (stackValid : (fullStack original).Valid)
    (stackRead : ∀ p, (fullStack original).Contains p → call.mem.canRead p 1 = true)
    (sourceRead : Crypto.P256.PointLoad.ARM64.Readable call.mem (pointRegion (s.reg 9#5))) :
    Crypto.P256.PointLoad.ARM64.Readable call.mem (pointRegion (call.reg 10#5)) := by
  cases again
  · have source : call.reg 10#5 = s.reg 9#5 := entry.point
    rw [source]
    exact sourceRead
  · have source : call.reg 10#5 = s.reg 2#5 + 144#64 := entry.point
    have point : pointRegion (call.reg 10#5) = slice (fullStack original) 2192 144 := by
      unfold pointRegion slice fullStack
      rw [source,position]
      congr 1
      bv_omega
    rw [point]
    exact ⟨slice_valid _ _ _ stackValid (by simp [fullStack]) (by decide),
      fun p h => stackRead p (slice_inside _ _ _ stackValid (by simp [fullStack]) (by decide) p h)⟩

theorem scalar_entry_alignment {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (stack : (original.reg 2#5).toNat % 16 = 0)
    (source : (s.reg 9#5).toNat % 8 = 0) (code : base.toNat % 2 = 0) :
    (call.reg 2#5).toNat % 16 = 0 ∧ (call.reg 10#5).toNat % 8 = 0 ∧
      (call.reg 12#5).toNat % 8 = 0 ∧ (call.reg 1#5).toNat % 2 = 0 := by
  have link : call.reg 1#5 = _ := entry.link
  have point : call.reg 10#5 = _ := entry.point
  have output : call.reg 12#5 = _ := entry.output
  have sp : call.reg 2#5 = s.reg 2#5 := entry.stack
  cases again <;>
    simp only [scalarCallOffset, if_true, Bool.false_eq_true, if_false] at link point output <;>
    rw [link,point,output,sp,position] <;> bv_omega

theorem scalar_output_write {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack original) call.mem) :
    Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (pointRegion (call.reg 12#5)) call.mem := by
  rw [scalar_output position entry]
  intro offset aligned within
  change offset + 8 ≤ 144 at within
  simp only [slice, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply write
  · cases again <;> simp [scalarOutputOffset, Nat.add_mod, aligned]
  · cases again <;> simp only [fullStack,scalarOutputOffset,if_true,Bool.false_eq_true,if_false] <;> omega

theorem scalar_input_resources {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (stackValid : (fullStack original).Valid)
    (stackRead : ∀ p, (fullStack original).Contains p → call.mem.canRead p 1 = true)
    (sourceRead : Crypto.P256.PointLoad.ARM64.Readable call.mem (pointRegion (s.reg 9#5)))
    (sourceApart : (pointRegion (s.reg 9#5)).Disjoint (fullStack original))
    (scalarRead : Crypto.P256.PointLoad.ARM64.Readable call.mem
      (⟨base + BitVec.ofInt 64 Crypto.BlsG1InSubgroup.Image.riscvScalarDelta,32⟩ : Region))
    (scalarApart : (fullStack original).Disjoint
      (⟨base + BitVec.ofInt 64 Crypto.BlsG1InSubgroup.Image.riscvScalarDelta,32⟩ : Region))
    (stackAligned : (original.reg 2#5).toNat % 16 = 0)
    (sourceAligned : (s.reg 9#5).toNat % 8 = 0) (codeAligned : base.toNat % 8 = 0) :
    Crypto.BlsG1Mul.Standard.RISCV64.EntryInputs call := by
  have baseEven : base.toNat % 2 = 0 := by omega
  have regions := scalar_point_regions position entry stackValid sourceRead.valid sourceApart
  have align := scalar_entry_alignment position entry stackAligned sourceAligned baseEven
  have scalar : call.reg 11#5 = _ := entry.scalar
  have callStack : call.reg 2#5 = original.reg 2#5 - 448#64 := entry.stack.trans position
  refine ⟨scalar_point_read position entry stackValid stackRead sourceRead,?_,align.2.1,?_,?_,?_⟩
  · rwa [scalar]
  · rw [scalar]
    change (base + 38832#64).toNat % 8 = 0
    bv_omega
  · intro p both
    exact regions.2.1 p ⟨both.2,both.1⟩
  · rw [scalar_stack callStack, scalar]
    intro p both
    exact scalarApart p ⟨slice_inside _ _ _ stackValid (by simp [fullStack]) (by decide) p both.1,both.2⟩

variable {base : Addr} {original s call : CPU} {again : Bool}

open Crypto.BlsG1Mul.Standard.RISCV64 (addBase entryLiteral EntryOutput)
open Crypto.BlsG1Add.Standard.RISCV64 (extent poolRegion oneRegion WriteWindow)

theorem scalar_output_resources
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (entry : ScalarEntry again base s call)
    (stackValid : (fullStack original).Valid)
    (stackRead : ∀ p, (fullStack original).Contains p → call.mem.canRead p 1 = true)
    (stackWrite : ∀ p, (fullStack original).Contains p → call.mem.canWrite p 1 = true)
    (windows : WriteWindow (fullStack original) call.mem)
    (aligned : (call.reg 12#5).toNat % 8 = 0)
    (literalApart : (fullStack original).Disjoint (entryLiteral call))
    (poolApart : ∀ op, (fullStack original).Disjoint
      (poolRegion ({call with pc := addBase call.pc} : CPU) op))
    (oneApart : (fullStack original).Disjoint (oneRegion ({call with pc := addBase call.pc} : CPU)))
    (codeApart : ∀ r, (fullStack original).Disjoint (extent ({call with pc := addBase call.pc} : CPU) r)) :
    EntryOutput (addBase call.pc) call := by
  obtain ⟨_,valid,stackApart,inside⟩ :=
    scalar_stack_bookkeeping position entry stackValid stackRead stackWrite
  have disjoint {r : Region} (apart : (fullStack original).Disjoint r) :
      (pointRegion (call.reg 12#5)).Disjoint r :=
    fun p both => apart p ⟨inside p both.1,both.2⟩
  exact ⟨valid,aligned,scalar_output_write position entry windows,stackApart,disjoint literalApart,
    fun op => disjoint (poolApart op),disjoint oneApart,fun r => disjoint (codeApart r)⟩

#print axioms scalar_output_resources
#print axioms scalar_output_write
#print axioms scalar_input_resources
#print axioms scalar_point_read
#print axioms scalar_entry_alignment
#print axioms scalar_stack_bookkeeping
#print axioms scalar_point_regions

end Crypto.BlsG1InSubgroup.RISCV64
