import Proofs.BlsG2Decode.Stack
import Proofs.BlsG2InSubgroup.Layout

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Decode.Geometry

open Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Slot Buffers locations workRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlice_valid regionSlices_disjoint)

variable (k : Core) (sp : Address)

/-- Byte offset of the predicate result in the decoder frame. Its two 288-byte
    temporaries immediately follow, below the predicate's nonvolatile saves. -/
def resultOffset : Core → Nat
  | .arm => 2528
  | .riscv => 2576
  | .x86 => 2688

def workOffset (arch : Core) := resultOffset arch + 288

def offset (arch : Core) : Slot → Nat
  | .input => arch.childArea
  | .result => resultOffset arch
  | .t1 => workOffset arch
  | .t2 => workOffset arch + 288

def ptr (atByte : Nat) := (k.frame sp).base + BitVec.ofNat 64 atByte

def loc := locations (ptr k sp k.childArea) (ptr k sp (workOffset k)) (ptr k sp (resultOffset k))

theorem point_location : loc k sp .input = k.activeSP sp := Core.point_base k sp

theorem slot_region (i : Slot) :
    pointRegion (loc k sp i) = regionSlice (k.frame sp) (offset k i) 288 := by
  cases i <;> simp only [loc, locations, offset, ptr, Slot.offset, regionSlice,
    pointRegion, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_zero]

theorem fits (i : Slot) : offset k i + 288 ≤ k.writable := by
  cases k <;> cases i <;> decide

theorem buffer_inside (valid : (k.frame sp).Valid) (i : Slot) (localSlot : i ≠ .input)
    (p : Address) (hit : (pointRegion (loc k sp i)).Contains p) :
    (k.slot sp .predicate).Contains p := by
  rw [slot_region] at hit
  apply regionSlice_subset _ _ _ _ _ valid (Nat.zero_le _) _ (k.extent .predicate) p hit
  cases k <;> cases i <;> first | contradiction | decide

theorem below (valid : (k.frame sp).Valid) (i : Slot) (start bytes : Nat)
    (endBefore : start + bytes ≤ offset k i) :
    (regionSlice (k.frame sp) start bytes).Disjoint (pointRegion (loc k sp i)) := by
  rw [slot_region]
  exact regionSlices_disjoint _ _ _ _ _ valid endBefore (fits k i)

/-- A predicate stack save lies between the work points and the input. -/
theorem above_work (valid : (k.frame sp).Valid) (i : Slot) (start bytes : Nat)
    (startAfter : workOffset k + 576 ≤ start) (endBefore : start + bytes ≤ k.predicate) :
    (regionSlice (k.frame sp) start bytes).Disjoint (pointRegion (loc k sp i)) := by
  by_cases original : i = .input
  · subst i
    exact below k sp valid .input start bytes (endBefore.trans (by cases k <;> decide))
  have order : offset k i + 288 ≤ workOffset k + 576 := by
    cases k <;> cases i <;> first | contradiction | decide
  have upper : k.predicate ≤ k.writable := by cases k <;> decide
  rw [slot_region]
  exact fun p h => regionSlices_disjoint _ _ _ _ _ valid (order.trans startAfter)
    (endBefore.trans upper) p h.symm

theorem aligned (entry : sp.toNat % 8 = 0) (space : k.writable ≤ sp.toNat)
    (off : Nat) (within : off ≤ k.writable) (multiple : off % 8 = 0) :
    (ptr k sp off).toNat % 8 = 0 := by
  have hi := sp.isLt
  have even : k.writable % 8 = 0 := by cases k <;> decide
  have start : (k.frame sp).base.toNat = sp.toNat - k.writable := by
    have endAt : (k.frame sp).base.toNat + k.writable = sp.toNat :=
      Crypto.HMACSHA256.frame_base_end sp k.writable space
    omega
  rw [ptr, BitVec.toNat_add, start, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : sp.toNat - k.writable + off < 2^64)]
  omega

theorem buffers (entry : sp.toNat % 8 = 0) (space : k.writable ≤ sp.toNat) :
    Buffers (ptr k sp k.childArea) (ptr k sp (workOffset k)) (ptr k sp (resultOffset k)) := by
  have valid := k.frame_valid sp space
  have input := fits k .input
  have output := fits k .result
  have work : workOffset k + 576 ≤ k.writable := by cases k <;> decide
  refine ⟨k.slot_valid sp valid .point, regionSlice_valid _ _ _ valid output,
    regionSlice_valid _ _ _ valid work, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact regionSlices_disjoint _ (workOffset k) 576 _ _ valid (by cases k <;> decide) input
  · exact fun p h => regionSlices_disjoint _ (resultOffset k) 288 _ _ valid
      (by cases k <;> decide) work p h.symm
  · exact regionSlices_disjoint _ (resultOffset k) 288 _ _ valid (by cases k <;> decide) input
  all_goals apply aligned k sp entry space <;> cases k <;> decide

#print axioms point_location
#print axioms slot_region
#print axioms fits
#print axioms buffer_inside
#print axioms below
#print axioms above_work
#print axioms aligned
#print axioms buffers

end Crypto.BlsG2Decode.Geometry
