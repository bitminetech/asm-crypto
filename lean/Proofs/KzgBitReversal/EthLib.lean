import EthLib.Cryptography.Kzg.BitReversal
import Proofs.KzgBitReversal.ReverseLoop

namespace Crypto.KzgBitReversal

private theorem reverseBitsAux_eq (bits source acc : Nat) :
    EthLib.Cryptography.Kzg.BitReversal.reverseBitsAux source acc bits =
      reverseLoop bits source acc := by
  induction bits generalizing source acc with
  | zero => rfl
  | succ bits ih =>
    have low : source &&& 1 < 2 ^ 1 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have next : (acc <<< 1) ||| (source &&& 1) = 2 * acc + source % 2 := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm acc]
      simpa only [Nat.pow_one] using congrArg (2 * acc + ·) (Nat.and_two_pow_sub_one_eq_mod source 1)
    rw [EthLib.Cryptography.Kzg.BitReversal.reverseBitsAux, reverseLoop, ih, next]
    simp [Nat.shiftRight_eq_div_pow]

theorem reversed_eq_ethlib (bits : Nat) (i : Index bits) :
    (reversed bits i).val =
      EthLib.Cryptography.Kzg.BitReversal.reverseBits i.val (2 ^ bits) := by
  rw [EthLib.Cryptography.Kzg.BitReversal.reverseBits, Nat.log2_two_pow,
    reverseBitsAux_eq, reverseLoop_reference]

/-- The byte sequence of each destination entry agrees with EthLib at every index. -/
theorem reference_eq_ethlib {α : Type} {bits : Nat} (source : Index bits → α) :
    Array.ofFn (reference source) =
      EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation (Array.ofFn source) := by
  apply Array.ext
  · simp [EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation]
  · intro i ha hb
    have hi : i < 2 ^ bits := by simpa using ha
    simp only [EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation,
      Array.size_ofFn, Array.getElem_ofFn, reference]
    congr 1
    apply Fin.ext
    exact reversed_eq_ethlib bits ⟨i, hi⟩

end Crypto.KzgBitReversal
