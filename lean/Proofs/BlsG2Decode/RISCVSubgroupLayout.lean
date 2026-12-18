import Proofs.BlsG2Decode.RISCVFrame
import Proofs.BlsG2Decode.PredicateLayout
import Proofs.BlsG2InSubgroup.RISCVResources

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsG2InSubgroup (Slot Callee Buffers)
open Crypto.BlsG2InSubgroup.RISCV64 (loc flagRegion slot frame low usage)
open Crypto.BlsFp12Conjugate (slice)

abbrev predicateStack := BlsG2InSubgroup.RISCV64.stack

structure Placed (s t : CPU) : Prop where
  stack : t.reg 2 = (s.reg 2) - 416#64
  point : t.reg 10 = t.reg 2
  flag : t.reg 11 = t.reg 2 + 288#64

variable {s t : CPU}

theorem subgroup_stack (h : Placed s t) :
    predicateStack t = Core.riscv.slot (s.reg 2) .predicate := by
  have addr := Core.riscv.predicate_base (s.reg 2)
  simp only [Core.childSP, Core.incoming, BitVec.sub_zero] at addr
  change Region.mk (t.reg 2 - 3488#64) 3488 = _
  rw [h.stack]
  exact congrArg (fun p => Region.mk p 3488) addr.symm

theorem subgroup_point (h : Placed s t) : slot t .input = pointSlot s := by
  change Region.mk (t.reg 10) 288 = _
  rw [h.point, h.stack]
  exact congrArg (fun p => Region.mk p 288) (Core.riscv.point_base (s.reg 2)).symm

theorem subgroup_flag (h : Placed s t) : flagRegion t = flagSlot s := by
  unfold flagRegion
  rw [h.flag, h.stack]
  exact congrArg (fun p => Region.mk p 8) (Core.riscv.flag_base (s.reg 2)).symm

theorem subgroup_offsets (h : Placed s t) :
    t.reg 10 = Geometry.ptr .riscv (s.reg 2) 3488 ∧
    t.reg 2 - 624#64 = Geometry.ptr .riscv (s.reg 2) 2864 ∧
    t.reg 2 - 912#64 = Geometry.ptr .riscv (s.reg 2) 2576 := by
  rw [h.point, h.stack]
  refine ⟨(Core.riscv.point_base (s.reg 2)).symm, ?_, ?_⟩ <;>
    change _ = (s.reg 2) - 3904#64 + _ <;> bv_omega

theorem subgroup_locations (h : Placed s t) : loc t = Geometry.loc .riscv (s.reg 2) := by
  obtain ⟨src, work, dst⟩ := subgroup_offsets h
  unfold loc
  rw [src, work, dst]
  rfl

theorem subgroup_layout (h : Placed s t) (aligned : (s.reg 2).toNat % 8 = 0)
    (space : 3904 ≤ (s.reg 2).toNat) :
    Buffers (t.reg 10) (t.reg 2 - 624#64) (t.reg 2 - 912#64) := by
  obtain ⟨src, work, dst⟩ := subgroup_offsets h
  rw [src, work, dst]
  exact Geometry.buffers .riscv (s.reg 2) aligned space

theorem subgroup_inside (h : Placed s t) (valid : (fullStack s).Valid) (i : Slot)
    (localSlot : i ≠ .input) (p : Addr) (hit : (slot t i).Contains p) :
    (predicateStack t).Contains p := by
  rw [subgroup_stack h]
  rw [slot, subgroup_locations h] at hit
  exact Geometry.buffer_inside .riscv (s.reg 2) valid i localSlot p hit

theorem subgroup_child_apart (h : Placed s t) (valid : (fullStack s).Valid)
    (k : Callee) (i : Slot) (separate : k = .signed → i ≠ .result) :
    (slice (predicateStack t) (low k - usage k) (usage k)).Disjoint (slot t i) := by
  have base : (predicateStack t).base = (fullStack s).base := by
    change t.reg 2 - 3488#64 = (s.reg 2) - 3904#64
    rw [h.stack]
    bv_omega
  rw [slot, subgroup_locations h, slice, base]
  apply Geometry.below .riscv (s.reg 2) valid i (low k - usage k) (usage k)
  cases k <;> cases i <;> first | decide | exact False.elim (separate rfl rfl)

theorem subgroup_saved_apart (h : Placed s t) (valid : (fullStack s).Valid) (i : Slot) :
    (frame t).Disjoint (slot t i) := by
  have placed : frame t = regionSlice (fullStack s) 3440 48 := by
    change Region.mk (t.reg 2 - 48#64) 48 = Region.mk ((s.reg 2) - 3904#64 + 3440#64) 48
    rw [h.stack]
    congr 1
    bv_omega
  rw [slot, subgroup_locations h, placed]
  exact Geometry.above_work .riscv (s.reg 2) valid i 3440 48 (by decide) (by decide)

theorem subgroup_disjoint (h : Placed s t) (valid : (fullStack s).Valid) :
    (predicateStack t).Disjoint (flagRegion t) ∧
    (predicateStack t).Disjoint (slot t .input) ∧
    (slot t .input).Disjoint (flagRegion t) := by
  rw [subgroup_stack h, subgroup_flag h, subgroup_point h]
  exact ⟨Core.riscv.separate _ valid .predicate .flag (by decide),
    Core.riscv.separate _ valid .predicate .point (by decide),
    Core.riscv.separate _ valid .point .flag (by decide)⟩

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

end Crypto.BlsG2Decode.RISCV64
