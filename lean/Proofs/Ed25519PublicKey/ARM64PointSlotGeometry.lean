import Proofs.Ed25519PublicKey.ARM64PointDataFlow

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointOperation)
open Crypto.Reference.SHA512Block (Word)

def pointResultOffset : PointOperation → Word
  | .addition => 800#64
  | .doubling => 480#64

def slotOffset (op : PointOperation) : DataArg → Word
  | .stack off => (BitVec.ofNat 12 off).zeroExtend 64
  | .result off => pointResultOffset op + (BitVec.ofNat 12 off).zeroExtend 64

theorem slot_address (op : PointOperation) (s : Arm64.State)
    (dst : s.readReg64 .x19 = s.sp + pointResultOffset op) (slot : DataArg) :
    fieldArgument slot s = s.sp + slotOffset op slot := by
  cases slot <;> simp only [fieldArgument, slotOffset, dst, BitVec.add_assoc]

theorem shifted_delta (p a b : Word) : p + a - (p + b) = a - b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (p + -p) + (a + -b) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]

private theorem fixed_slots (op : PointOperation) :
    ∀ (i j : Fin op.slots.length), let a := op.slots[i.val]; let b := op.slots[j.val]
      a ≠ b → let delta := (slotOffset op a - slotOffset op b).toNat
        32 ≤ delta ∧ delta ≤ 2^64 - 32 := by
  cases op <;> decide +kernel

private theorem fixed_extent (op : PointOperation) :
    ∀ i : Fin op.slots.length, (slotOffset op (op.slots[i.val])).toNat ≤ 1024 := by
  cases op <;> decide +kernel

set_option maxRecDepth 8192 in
theorem pointSlots_of_destination (op : PointOperation) (s : Arm64.State)
    (dst : s.readReg64 .x19 = s.sp + pointResultOffset op) : PointSlots op s := by
  constructor
  · intro a ha b hb distinct j
    obtain ⟨ia, aBound, aSlot⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨ib, bBound, bSlot⟩ := List.mem_iff_getElem.mp hb
    have gap := fixed_slots op ⟨ia, aBound⟩ ⟨ib, bBound⟩ (by simpa only [aSlot, bSlot] using distinct)
    dsimp only at gap
    rw [aSlot, bSlot] at gap
    rw [slot_address op s dst a, slot_address op s dst b, BitVec.add_assoc, shifted_delta]
    have delta : slotOffset op a + BitVec.ofNat 64 j.val - slotOffset op b =
        (slotOffset op a - slotOffset op b) + BitVec.ofNat 64 j.val := by
      simp only [BitVec.sub_eq_add_neg]
      ac_rfl
    rw [delta, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega),
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  · intro a ha j
    obtain ⟨ia, aBound, aSlot⟩ := List.mem_iff_getElem.mp ha
    have small := fixed_extent op ⟨ia, aBound⟩
    rw [aSlot] at small
    rw [slot_address op s dst a, BitVec.add_assoc, BitVec.sub_eq_add_neg s.sp, shifted_delta,
      BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (64#64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val < 2^64),
      Nat.mod_eq_of_lt (by have := j.isLt; omega : (slotOffset op a).toNat + j.val < 2^64),
      Nat.mod_eq_of_lt (by have := j.isLt; omega : (slotOffset op a).toNat + j.val + 64 < 2^64)]
    omega

end Crypto.Ed25519.PublicKey.ARM64
