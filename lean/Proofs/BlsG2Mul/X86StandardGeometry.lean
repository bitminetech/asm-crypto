import Proofs.BlsG2Mul.X86StandardResources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86
variable [BlsG2Double.X86_64.FeatureProfile]
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

inductive Slot where | acc | selected | result deriving DecidableEq

def Slot.addr (s : Cpu) : Slot → Word
  | .acc => work s
  | .selected => work s+288#64
  | .result => output s

def Slot.region (s : Cpu) (p : Slot) := pointRegion (p.addr s)

theorem acc_slice (s : Cpu) : Slot.acc.region s = slice (stackRegion s) 2464 288 := by
  change Region.mk (s.regs.get .rsp-632#64) 288 = Region.mk (s.regs.get .rsp-3096#64+2464#64) 288
  congr 1
  bv_omega

theorem selected_slice (s : Cpu) : Slot.selected.region s = slice (stackRegion s) 2752 288 := by
  change Region.mk (s.regs.get .rsp-632#64+288#64) 288 = Region.mk (s.regs.get .rsp-3096#64+2752#64) 288
  congr 1
  bv_omega

theorem saved_base (s : Cpu) : (saved s).base = s.regs.get .rsp-48#64 := by
  change s.regs.get .rsp-3096#64+3048#64 = _
  bv_omega

theorem childLink_base (s : Cpu) : (childLink s).base = work s-8#64 := by
  change s.regs.get .rsp-3096#64+2456#64 = s.regs.get .rsp-632#64-8#64
  bv_omega

variable {base : Word} (c : Invocation base)
namespace Invocation

include c

theorem work_aligned : (work c.cpu).toNat % 16 = 0 := by
  have h := c.alignedStack
  unfold work
  rw [BitVec.toNat_sub]
  change ((2^64 - 632 + (c.cpu.regs.get .rsp).toNat) % 2^64) % 16 = 0
  omega

theorem aligned_slot (i : Slot) : (i.addr c.cpu).toNat % 8 = 0 := by
  have h := c.work_aligned
  cases i with
  | result => exact c.alignedOutput
  | acc => change (work c.cpu).toNat % 8 = 0; omega
  | selected =>
    change (work c.cpu+288#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((work c.cpu).toNat+288) % 8 = 0
    omega

theorem acc_valid : (Slot.acc.region c.cpu).Valid := by
  rw [acc_slice]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 3096; decide) (by decide)

theorem acc_inside (p : Word) : (Slot.acc.region c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [acc_slice]
  exact slice_inside _ _ _ c.stackValid (by change 2464 + 288 ≤ 3096; decide) (by decide) p

theorem selected_valid : (Slot.selected.region c.cpu).Valid := by
  rw [selected_slice]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 3096; decide) (by decide)

theorem selected_inside (p : Word) : (Slot.selected.region c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [selected_slice]
  exact slice_inside _ _ _ c.stackValid (by change 2752 + 288 ≤ 3096; decide) (by decide) p

theorem saved_valid : (saved c.cpu).Valid := by
  rw [saved]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 3096; decide) (by decide)

theorem saved_inside (p : Word) : (saved c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [saved]
  exact slice_inside _ _ _ c.stackValid (by change 3048 + 48 ≤ 3096; decide) (by decide) p

theorem childStack_valid : (childStack c.cpu).Valid := by
  rw [childStack]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 3096; decide) (by decide)

theorem childStack_inside (p : Word) : (childStack c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [childStack]
  exact slice_inside _ _ _ c.stackValid (by change 0 + 2464 ≤ 3096; decide) (by decide) p

theorem acc_selected : (Slot.acc.region c.cpu).Disjoint (Slot.selected.region c.cpu) := by
  rw [acc_slice,selected_slice]
  exact slices_disjoint _ 2464 288 2752 288 c.stackValid (by decide) (by change _ ≤ 3096; decide) (by decide) (by decide)

theorem acc_saved : (Slot.acc.region c.cpu).Disjoint (saved c.cpu) := by
  rw [acc_slice,saved]
  exact slices_disjoint _ 2464 288 3048 48 c.stackValid (by decide) (by change _ ≤ 3096; decide) (by decide) (by decide)

theorem selected_saved : (Slot.selected.region c.cpu).Disjoint (saved c.cpu) := by
  rw [selected_slice,saved]
  exact slices_disjoint _ 2752 288 3048 48 c.stackValid (by decide) (by change _ ≤ 3096; decide) (by decide) (by decide)

theorem childStack_acc : (childStack c.cpu).Disjoint (Slot.acc.region c.cpu) := by
  rw [childStack,acc_slice]
  exact slices_disjoint _ 0 2464 2464 288 c.stackValid (by decide) (by change _ ≤ 3096; decide) (by decide) (by decide)

theorem childStack_selected : (childStack c.cpu).Disjoint (Slot.selected.region c.cpu) := by
  rw [childStack,selected_slice]
  exact slices_disjoint _ 0 2464 2752 288 c.stackValid (by decide) (by change _ ≤ 3096; decide) (by decide) (by decide)

theorem childStack_saved : (childStack c.cpu).Disjoint (saved c.cpu) := by
  rw [childStack,saved]
  exact slices_disjoint _ 0 2464 3048 48 c.stackValid (by decide) (by change _ ≤ 3096; decide) (by decide) (by decide)

theorem valid (i : Slot) : (i.region c.cpu).Valid := by
  cases i
  · exact c.acc_valid
  · exact c.selected_valid
  · exact c.outputValid

theorem slot_exclusive (i : Slot) (p : Word) (hit : (i.region c.cpu).Contains p) :
    (scopeAt base c.cpu).exclusive p := by
  cases i
  · exact .inr (c.acc_inside p hit)
  · exact .inr (c.selected_inside p hit)
  · exact .inl hit

theorem apart (i j : Slot) (h : i ≠ j) : (i.region c.cpu).Disjoint (j.region c.cpu) := by
  cases i <;> cases j <;> try contradiction
  · exact c.acc_selected
  · exact fun p hit => c.stackOutput p ⟨c.acc_inside _ hit.1,hit.2⟩
  · exact fun p hit => c.acc_selected p ⟨hit.2,hit.1⟩
  · exact fun p hit => c.stackOutput p ⟨c.selected_inside _ hit.1,hit.2⟩
  · exact fun p hit => c.stackOutput p ⟨c.acc_inside _ hit.2,hit.1⟩
  · exact fun p hit => c.stackOutput p ⟨c.selected_inside _ hit.2,hit.1⟩

theorem child_slot (i : Slot) : (childStack c.cpu).Disjoint (i.region c.cpu) := by
  cases i
  · exact c.childStack_acc
  · exact c.childStack_selected
  · exact fun p hit => c.stackOutput p ⟨c.childStack_inside _ hit.1,hit.2⟩

theorem slot_saved (i : Slot) : (i.region c.cpu).Disjoint (saved c.cpu) := by
  cases i
  · exact c.acc_saved
  · exact c.selected_saved
  · exact fun p hit => c.stackOutput p ⟨c.saved_inside _ hit.2,hit.1⟩

theorem slot_read (i : Slot) (p : Word) (h : (i.region c.cpu).Contains p) :
    canonical p = true ∧ c.authority.readable p :=
  (c.slot_exclusive i p h).elim (c.readOutput p) (c.readStack p)

theorem slot_write (i : Slot) (p : Word) (h : (i.region c.cpu).Contains p) :
    canonical p = true ∧ c.authority.writable p :=
  (c.slot_exclusive i p h).elim (c.writeOutput p) (c.writeStack p)

theorem slot_away (i : Slot) {r : Region} (out : (pointRegion (output c.cpu)).Disjoint r)
    (stack : (stackRegion c.cpu).Disjoint r) : (i.region c.cpu).Disjoint r :=
  fun p hit => (c.slot_exclusive i p hit.1).elim (fun q => out p ⟨q,hit.2⟩) (fun q => stack p ⟨q,hit.2⟩)

theorem childLink_valid : (childLink c.cpu).Valid :=
  slice_valid _ 2456 8 c.stackValid (by change _ ≤ 3096; decide) (by decide)

theorem childLink_inside (p : Word) (hit : (childLink c.cpu).Contains p) :
    (childStack c.cpu).Contains p := by
  have valid := c.stackValid
  have loc := slice_inside _ 2456 8 valid (by change _ ≤ 3096; decide) (by decide) p hit
  change (c.cpu.regs.get .rsp-3096#64+0#64).toNat ≤ p.toNat ∧ p.toNat < (c.cpu.regs.get .rsp-3096#64+0#64).toNat + 2464
  change _ ∧ p.toNat < (c.cpu.regs.get .rsp-3096#64+2456#64).toNat + 8 at hit
  rw [BitVec.add_zero]
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by
    change (c.cpu.regs.get .rsp-3096#64).toNat+3096 ≤ 2^64 at valid
    change (c.cpu.regs.get .rsp-3096#64).toNat+2456 < 2^64
    omega)] at hit
  exact ⟨loc.1,hit.2⟩

end Invocation
#print axioms Invocation.apart
#print axioms Invocation.slot_away
end Crypto.BlsG2Mul.Standard.X86_64
