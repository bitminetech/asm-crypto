import Mathlib.Data.Nat.Basic

namespace Crypto.KzgBitReversal

abbrev Index (bits : Nat) := Fin (2 ^ bits)

/-- Reverse the fixed-width binary index, retaining leading zero bits. -/
def reversed (bits : Nat) (i : Index bits) : Index bits :=
  let value := (BitVec.ofNat bits i.val).reverse
  ⟨value.toNat, value.isLt⟩

@[simp] theorem reversed_reversed (bits : Nat) (i : Index bits) :
    reversed bits (reversed bits i) = i := by
  apply Fin.ext
  let word := BitVec.ofNat bits i.val
  have fold : BitVec.ofNat bits word.reverse.toNat = word.reverse := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt word.reverse.isLt]
  change (BitVec.ofNat bits word.reverse.toNat).reverse.toNat = i.val
  rw [fold, BitVec.reverse_reverse_eq]
  exact Nat.mod_eq_of_lt i.isLt

/-- Each entry in the destination is the original entry at its reversed index. -/
def reference {α : Type} {bits : Nat} (source : Index bits → α) : Index bits → α :=
  fun i => source (reversed bits i)

end Crypto.KzgBitReversal
