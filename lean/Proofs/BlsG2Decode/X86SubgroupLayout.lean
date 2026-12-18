import Proofs.BlsG2Decode.X86Checkpoints
import Proofs.BlsG2Decode.PredicateLayout
import Proofs.BlsG2InSubgroup.X86Resources

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsG2InSubgroup (Slot Callee Buffers)
open Crypto.BlsG2InSubgroup.X86_64 (loc flagRegion slot usage entrySaved activeStack entryLink)
open Crypto.BlsFp12Conjugate (slice)

abbrev predicateStack := BlsG2InSubgroup.X86_64.stack

variable {base : Val} {s prior t : Cpu}

theorem subgroup_stack (h : SubgroupEntered base s prior t) :
    predicateStack t = Core.x86.slot (s.regs.get .rsp) .predicate :=
  (subgroup_slots h).2

theorem subgroup_point (h : SubgroupEntered base s prior t) :
    slot t .input = Core.x86.slot (s.regs.get .rsp) .point := by
  change Region.mk (t.regs.get .rdi) 288 = _
  rw [h.point, point_slice]
  rfl

theorem subgroup_flag (h : SubgroupEntered base s prior t) :
    flagRegion t = Core.x86.slot (s.regs.get .rsp) .flag :=
  (subgroup_slots h).1

theorem subgroup_link_slot (h : SubgroupEntered base s prior t) :
    entryLink t = Core.x86.slot (s.regs.get .rsp) .link := by
  unfold entryLink
  rw [h.stack]
  exact congrArg (fun p => Region.mk p 8) (childLink_base s).symm

theorem subgroup_offsets (h : SubgroupEntered base s prior t) :
    t.regs.get .rdi = Geometry.ptr .x86 (s.regs.get .rsp) 3616 ∧
    activeStack t + 288#64 = Geometry.ptr .x86 (s.regs.get .rsp) 2976 ∧
    activeStack t = Geometry.ptr .x86 (s.regs.get .rsp) 2688 := by
  unfold activeStack
  rw [h.point, h.stack]
  refine ⟨(Core.x86.point_base (s.regs.get .rsp)).symm, ?_, ?_⟩ <;>
    change _ = s.regs.get .rsp - 3976#64 + _ <;> bv_omega

theorem subgroup_locations (h : SubgroupEntered base s prior t) : loc t = Geometry.loc .x86 (s.regs.get .rsp) := by
  obtain ⟨src, work, dst⟩ := subgroup_offsets h
  unfold loc
  rw [src, work, dst]
  rfl

theorem subgroup_layout (h : SubgroupEntered base s prior t) (aligned : (s.regs.get .rsp).toNat % 8 = 0)
    (space : 3976 ≤ (s.regs.get .rsp).toNat) :
    Buffers (t.regs.get .rdi) (activeStack t + 288#64) (activeStack t) := by
  obtain ⟨src, work, dst⟩ := subgroup_offsets h
  rw [src, work, dst]
  exact Geometry.buffers .x86 (s.regs.get .rsp) aligned space

theorem subgroup_inside (h : SubgroupEntered base s prior t) (valid : (workStack s).Valid) (i : Slot)
    (localSlot : i ≠ .input) (p : Address) (hit : (slot t i).Contains p) :
    (predicateStack t).Contains p := by
  rw [subgroup_stack h]
  rw [slot, subgroup_locations h] at hit
  exact Geometry.buffer_inside .x86 (s.regs.get .rsp) valid i localSlot p hit

theorem subgroup_child_apart (h : SubgroupEntered base s prior t) (valid : (workStack s).Valid)
    (k : Callee) (i : Slot) :
    (slice (predicateStack t) (2680 - usage k) (usage k)).Disjoint (slot t i) := by
  have addr : (predicateStack t).base = (workStack s).base := by
    change t.regs.get .rsp - 3608#64 = s.regs.get .rsp - 3976#64
    rw [h.stack]
    bv_omega
  rw [slot, subgroup_locations h, slice, addr]
  apply Geometry.below .x86 (s.regs.get .rsp) valid i (2680 - usage k) (usage k)
  cases k <;> cases i <;> decide

theorem subgroup_link_apart (h : SubgroupEntered base s prior t) (valid : (workStack s).Valid) (i : Slot) :
    (BlsG2InSubgroup.X86_64.childLink t).Disjoint (slot t i) := by
  have addr : (predicateStack t).base = (workStack s).base := by
    change t.regs.get .rsp - 3608#64 = s.regs.get .rsp - 3976#64
    rw [h.stack]
    bv_omega
  rw [slot, subgroup_locations h]
  change (slice (predicateStack t) 2680 8).Disjoint _
  rw [slice, addr]
  apply Geometry.below .x86 (s.regs.get .rsp) valid i 2680 8
  cases i <;> decide

theorem subgroup_saved_apart (h : SubgroupEntered base s prior t) (valid : (workStack s).Valid) (i : Slot) :
    (entrySaved t).Disjoint (slot t i) := by
  have placed : entrySaved t = regionSlice (workStack s) 3560 48 := by
    change Region.mk (t.regs.get .rsp - 48#64) 48 = Region.mk ((s.regs.get .rsp) - 3976#64 + 3560#64) 48
    rw [h.stack]
    congr 1
    bv_omega
  rw [slot, subgroup_locations h, placed]
  exact Geometry.above_work .x86 (s.regs.get .rsp) valid i 3560 48 (by decide) (by decide)

theorem subgroup_disjoint (h : SubgroupEntered base s prior t) (valid : (workStack s).Valid) :
    (predicateStack t).Disjoint (flagRegion t) ∧
    (predicateStack t).Disjoint (slot t .input) ∧
    (slot t .input).Disjoint (flagRegion t) := by
  rw [subgroup_stack h, subgroup_flag h, subgroup_point h]
  exact ⟨Core.x86.separate _ valid .predicate .flag (by decide),
    Core.x86.separate _ valid .predicate .point (by decide),
    Core.x86.separate _ valid .point .flag (by decide)⟩

#print axioms subgroup_stack
#print axioms subgroup_point
#print axioms subgroup_flag
#print axioms subgroup_link_slot
#print axioms subgroup_offsets
#print axioms subgroup_locations
#print axioms subgroup_layout
#print axioms subgroup_inside
#print axioms subgroup_child_apart
#print axioms subgroup_link_apart
#print axioms subgroup_saved_apart
#print axioms subgroup_disjoint

end Crypto.BlsG2Decode.X86_64
