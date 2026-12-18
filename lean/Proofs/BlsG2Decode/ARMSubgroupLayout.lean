import Proofs.BlsG2Decode.ARMStack
import Proofs.BlsG2Decode.PredicateLayout
import Proofs.BlsG2InSubgroup.ARMResources

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsG2InSubgroup (Slot Callee Buffers)
open Crypto.BlsG2InSubgroup.ARM64 (loc flagRegion slot frame low usage)
open Crypto.BlsFp12Conjugate (slice)

abbrev predicateStack := BlsG2InSubgroup.ARM64.stack

structure Placed (s t : State) : Prop where
  stack : t.sp = s.sp - 400#64
  point : t.readReg64 .x0 = t.sp
  flag : t.readReg64 .x1 = t.sp + 288#64

variable {s t : State}

theorem subgroup_stack (h : Placed s t) :
    predicateStack t = Core.arm.slot s.sp .predicate := by
  have addr := Core.arm.predicate_base s.sp
  simp only [Core.childSP, Core.incoming, BitVec.sub_zero] at addr
  change Region.mk (t.sp - 3488#64) 3488 = _
  rw [h.stack]
  exact congrArg (fun p => Region.mk p 3488) addr.symm

theorem subgroup_point (h : Placed s t) : slot t .input = pointSlot s := by
  change Region.mk (t.readReg64 .x0) 288 = _
  rw [h.point, h.stack]
  exact congrArg (fun p => Region.mk p 288) (Core.arm.point_base s.sp).symm

theorem subgroup_flag (h : Placed s t) : flagRegion t = flagSlot s := by
  unfold flagRegion
  rw [h.flag, h.stack]
  exact congrArg (fun p => Region.mk p 8) (Core.arm.flag_base s.sp).symm

theorem subgroup_offsets (h : Placed s t) :
    t.readReg64 .x0 = Geometry.ptr .arm s.sp 3488 ∧
    t.sp - 672#64 = Geometry.ptr .arm s.sp 2816 ∧
    t.sp - 960#64 = Geometry.ptr .arm s.sp 2528 := by
  rw [h.point, h.stack]
  refine ⟨(Core.arm.point_base s.sp).symm, ?_, ?_⟩ <;>
    change _ = s.sp - 3888#64 + _ <;> bv_omega

theorem subgroup_locations (h : Placed s t) : loc t = Geometry.loc .arm s.sp := by
  obtain ⟨src, work, dst⟩ := subgroup_offsets h
  unfold loc
  rw [src, work, dst]
  rfl

theorem subgroup_layout (h : Placed s t) (aligned : s.sp.toNat % 8 = 0)
    (space : 3888 ≤ s.sp.toNat) :
    Buffers (t.readReg64 .x0) (t.sp - 672#64) (t.sp - 960#64) := by
  obtain ⟨src, work, dst⟩ := subgroup_offsets h
  rw [src, work, dst]
  exact Geometry.buffers .arm s.sp aligned space

theorem subgroup_inside (h : Placed s t) (valid : (stack s).Valid) (i : Slot)
    (localSlot : i ≠ .input) (p : Address) (hit : (slot t i).Contains p) :
    (predicateStack t).Contains p := by
  rw [subgroup_stack h]
  rw [slot, subgroup_locations h] at hit
  exact Geometry.buffer_inside .arm s.sp valid i localSlot p hit

theorem subgroup_child_apart (h : Placed s t) (valid : (stack s).Valid)
    (k : Callee) (i : Slot) (separate : k = .signed → i ≠ .result) :
    (slice (predicateStack t) (low k - usage k) (usage k)).Disjoint (slot t i) := by
  have base : (predicateStack t).base = (stack s).base := by
    change t.sp - 3488#64 = s.sp - 3888#64
    rw [h.stack]
    bv_omega
  rw [slot, subgroup_locations h, slice, base]
  apply Geometry.below .arm s.sp valid i (low k - usage k) (usage k)
  cases k <;> cases i <;> first | decide | exact False.elim (separate rfl rfl)

theorem subgroup_saved_apart (h : Placed s t) (valid : (stack s).Valid) (i : Slot) :
    (frame t).Disjoint (slot t i) := by
  have placed : frame t = regionSlice (stack s) 3392 96 := by
    change Region.mk (t.sp - 96#64) 96 = Region.mk (s.sp - 3888#64 + 3392#64) 96
    rw [h.stack]
    congr 1
    bv_omega
  rw [slot, subgroup_locations h, placed]
  exact Geometry.above_work .arm s.sp valid i 3392 96 (by decide) (by decide)

theorem subgroup_disjoint (h : Placed s t) (valid : (stack s).Valid) :
    (predicateStack t).Disjoint (flagRegion t) ∧
    (predicateStack t).Disjoint (slot t .input) ∧
    (slot t .input).Disjoint (flagRegion t) := by
  rw [subgroup_stack h, subgroup_flag h, subgroup_point h]
  exact ⟨Core.arm.separate _ valid .predicate .flag (by decide),
    Core.arm.separate _ valid .predicate .point (by decide),
    Core.arm.separate _ valid .point .flag (by decide)⟩

#print axioms subgroup_stack
#print axioms subgroup_point
#print axioms subgroup_flag
#print axioms subgroup_offsets
#print axioms subgroup_locations
#print axioms subgroup_layout
#print axioms subgroup_inside
#print axioms subgroup_child_apart
#print axioms subgroup_saved_apart
#print axioms subgroup_disjoint

end Crypto.BlsG2Decode.ARM64
