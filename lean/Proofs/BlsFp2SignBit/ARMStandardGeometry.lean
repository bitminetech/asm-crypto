import Proofs.BlsFp2SignBit.ARMStandardEntry
import Proofs.BlsFpSignBit.ARMStandardCall

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported

abbrev coefficientBytes := 48
abbrev componentStackBytes := 320
abbrev wrapperStackBytes := 112

def codeRegion (base : Word) : Region := ⟨base, 168⟩
def stackRegion (s : State) : Region := ⟨s.sp - 432#64, 432⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 96⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 8⟩

def slice (r : Region) (offset bytes : Nat) : Region := ⟨r.base + BitVec.ofNat 64 offset, bytes⟩

def childStack (s : State) := slice (stackRegion s) 0 componentStackBytes
def savedFrame (s : State) := slice (stackRegion s) componentStackBytes 96
def signSlot (s : State) (upper : Bool) := slice (stackRegion s) (416 + if upper then 8 else 0) 8
def coefficient (s : State) (upper : Bool) := slice (inputRegion s) (if upper then 48 else 0) coefficientBytes

theorem slice_base {r : Region} {offset : Nat} (valid : r.Valid) (inside : offset < r.bytes) (bytes : Nat) :
    (slice r offset bytes).base.toNat = r.base.toNat + offset := by
  have bound : r.base.toNat + r.bytes ≤ 2 ^ 64 := valid
  have noWrap : r.base.toNat + offset < 2 ^ 64 := by omega
  unfold slice
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt noWrap]

theorem slice_valid {r : Region} {offset bytes : Nat} (valid : r.Valid) (positive : 0 < bytes)
    (inside : offset + bytes ≤ r.bytes) : (slice r offset bytes).Valid := by
  unfold Region.Valid
  rw [slice_base valid (by omega) bytes]
  have bound : r.base.toNat + r.bytes ≤ 2 ^ 64 := valid
  change r.base.toNat + offset + bytes ≤ 2 ^ 64
  omega

theorem slice_subset {r : Region} {offset bytes : Nat} (valid : r.Valid) (positive : 0 < bytes)
    (inside : offset + bytes ≤ r.bytes) (p : Word) : (slice r offset bytes).Contains p → r.Contains p := by
  intro h
  unfold Region.Contains at h ⊢
  rw [slice_base valid (by omega) bytes] at h
  change r.base.toNat + offset ≤ p.toNat ∧ p.toNat < r.base.toNat + offset + bytes at h
  omega

theorem slice_disjoint {r : Region} {o₁ n₁ o₂ n₂ : Nat} (valid : r.Valid)
    (a : o₁ < r.bytes) (b : o₂ < r.bytes) (apart : o₁ + n₁ ≤ o₂) :
    (slice r o₁ n₁).Disjoint (slice r o₂ n₂) := by
  intro p ⟨left, right⟩
  unfold Region.Contains at left right
  rw [slice_base valid a n₁] at left
  rw [slice_base valid b n₂] at right
  have before : p.toNat < r.base.toNat + o₁ + n₁ := left.2
  have after : r.base.toNat + o₂ ≤ p.toNat := right.1
  omega

theorem child_stack_geometry (initial current : State) (sp : current.sp = initial.sp - 112#64) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion current = childStack initial := by
  simp [Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion, childStack, slice, stackRegion, sp, BitVec.sub_sub]

theorem sign_slot_geometry (s : State) (upper : Bool) :
    (signSlot s upper).base = s.sp - 112#64 + (if upper then 104#64 else 96#64) := by
  cases upper <;> simp [signSlot, stackRegion, slice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem coefficient_geometry (s : State) (upper : Bool) :
    (coefficient s upper).base = s.readReg64 .x0 + (if upper then 48#64 else 0#64) := by
  cases upper <;> rfl

end Crypto.BlsFp2SignBit.ARM64.StandardCall
