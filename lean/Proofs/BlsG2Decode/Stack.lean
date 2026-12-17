import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false

namespace Crypto.BlsG2Decode

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  regionSlice_subset)

inductive Core where
  | x86 | arm | riscv
  deriving DecidableEq

namespace Core

/-- The entry return address on x86 is borrowed read-only above the writable frame. -/
def incoming : Core → Nat
  | .x86 => 8
  | _ => 0

def saved : Core → Nat
  | .x86 => 48
  | .arm => 96
  | .riscv => 112

def locals : Core → Nat
  | .x86 => 312
  | _ => 304

def parser : Core → Nat
  | .x86 => 1728
  | .arm => 1824
  | .riscv => 1936

def predicate : Core → Nat
  | .x86 => 3608
  | _ => 3488

def childArea (k : Core) := k.predicate + k.incoming
def writable (k : Core) := k.childArea + k.locals + k.saved
def stackBytes (k : Core) := k.writable + k.incoming

theorem budgets : stackBytes .x86 = 3984 ∧ stackBytes .arm = 3888 ∧
    stackBytes .riscv = 3904 := by decide

theorem within_limit (k : Core) : k.stackBytes ≤ 4096 := by cases k <;> decide

variable (k : Core) (sp : Address)

def frame : Region := ⟨sp - BitVec.ofNat 64 k.writable, k.writable⟩
def activeSP := sp - BitVec.ofNat 64 (k.locals + k.saved)
def childSP := k.activeSP sp - BitVec.ofNat 64 k.incoming

inductive Slot where
  | predicate | parser | link | point | flag | saved
  deriving DecidableEq

def offset : Slot → Nat
  | .predicate => 0
  | .parser => k.predicate - k.parser
  | .link => k.predicate
  | .point => k.childArea
  | .flag => k.childArea + 288
  | .saved => k.childArea + k.locals

def width : Slot → Nat
  | .predicate => k.predicate
  | .parser => k.parser
  | .link => k.incoming
  | .point => 288
  | .flag => 8
  | .saved => k.saved

def slot (i : Slot) := regionSlice (k.frame sp) (k.offset i) (k.width i)

theorem frame_valid (available : k.writable ≤ sp.toNat) : (k.frame sp).Valid := by
  have small : k.writable < 2^64 := by cases k <;> decide
  have le : BitVec.ofNat 64 k.writable ≤ sp := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using available
  unfold frame Region.Valid
  rw [BitVec.toNat_sub_of_le le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  change sp.toNat - k.writable + k.writable ≤ 2^64
  rw [Nat.sub_add_cancel available]
  exact Nat.le_of_lt sp.isLt

theorem extent (i : Slot) : k.offset i + k.width i ≤ k.writable := by
  cases k <;> cases i <;> decide

theorem slot_valid (valid : (k.frame sp).Valid) (i : Slot) : (k.slot sp i).Valid :=
  regionSlice_valid _ _ _ valid (k.extent i)

theorem inside (valid : (k.frame sp).Valid) (i : Slot) (p : Address)
    (hit : (k.slot sp i).Contains p) : (k.frame sp).Contains p :=
  regionSlice_inside _ _ _ valid (k.extent i) p hit

/-- Calls reuse the lower part of the frame and cannot overwrite the point,
    the validity flag or the caller's saved registers through their own stacks. -/
theorem parser_inside (valid : (k.frame sp).Valid) (p : Address)
    (hit : (k.slot sp .parser).Contains p) : (k.slot sp .predicate).Contains p :=
  regionSlice_subset _ _ _ _ _ valid (Nat.zero_le _)
    (by cases k <;> decide) (k.extent .predicate) p hit

def rank : Slot → Nat
  | .parser | .predicate => 0
  | .link => 1
  | .point => 2
  | .flag => 3
  | .saved => 4

theorem ordered (a b : Slot) (h : rank a < rank b) : k.offset a + k.width a ≤ k.offset b := by
  cases a <;> cases b <;> simp [rank] at h <;> cases k <;> decide

theorem separate (valid : (k.frame sp).Valid) (a b : Slot) (h : rank a < rank b) :
    (k.slot sp a).Disjoint (k.slot sp b) :=
  regionSlices_disjoint _ _ _ _ _ valid (k.ordered a b h) (k.extent b)

theorem point_base : (k.slot sp .point).base = k.activeSP sp := by
  cases k <;> simp only [slot, regionSlice, frame, offset, activeSP, writable, childArea,
    predicate, incoming, locals, saved] <;> bv_omega

theorem flag_base : (k.slot sp .flag).base = k.activeSP sp + 288#64 := by
  cases k <;> simp only [slot, regionSlice, frame, offset, activeSP, writable, childArea,
    predicate, incoming, locals, saved] <;> bv_omega

theorem link_base : (k.slot sp .link).base = k.childSP sp := by
  cases k <;> simp only [slot, regionSlice, frame, offset, childSP, activeSP, writable, childArea,
    predicate, incoming, locals, saved] <;> bv_omega

theorem predicate_base : (k.slot sp .predicate).base = k.childSP sp - BitVec.ofNat 64 k.predicate := by
  cases k <;> simp only [slot, regionSlice, frame, offset, childSP, activeSP, writable, childArea,
    predicate, incoming, locals, saved] <;> bv_omega

theorem parser_base : (k.slot sp .parser).base = k.childSP sp - BitVec.ofNat 64 k.parser := by
  cases k <;> simp only [slot, regionSlice, frame, offset, childSP, activeSP, writable, childArea,
    predicate, parser, incoming, locals, saved] <;> bv_omega

theorem saved_base : (k.slot sp .saved).base = sp - BitVec.ofNat 64 k.saved := by
  cases k <;> simp only [slot, regionSlice, frame, offset, writable, childArea,
    predicate, incoming, locals, saved] <;> bv_omega

#print axioms budgets
#print axioms within_limit
#print axioms frame_valid
#print axioms extent
#print axioms slot_valid
#print axioms inside
#print axioms parser_inside
#print axioms ordered
#print axioms separate
#print axioms point_base
#print axioms flag_base
#print axioms link_base
#print axioms predicate_base
#print axioms parser_base
#print axioms saved_base

end Core
end Crypto.BlsG2Decode
