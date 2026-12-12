import Proofs.Ed25519PointDecode.RISCV64Checks
import Proofs.X25519Add.RISCV64Serial

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add (Words ofLE_words B)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open EthLib.Base.ByteOrder (ofLE)

def slotWords (s : CPU) (offset : Nat) : Words :=
  memoryWords s (s.reg 2#5 + BitVec.ofNat 64 offset)

theorem words_injective (a b : Words) (same : a.value = b.value) : a = b := by
  have alo := a.low.isLt
  have aml := a.midLow.isLt
  have amh := a.midHigh.isLt
  have ahi := a.high.isLt
  have blo := b.low.isLt
  have bml := b.midLow.isLt
  have bmh := b.midHigh.isLt
  have bhi := b.high.isLt
  simp only [Words.value, B, Nat.reducePow] at same
  have h0 : a.low = b.low := BitVec.eq_of_toNat_eq (by omega)
  have h1 : a.midLow = b.midLow := BitVec.eq_of_toNat_eq (by omega)
  have h2 : a.midHigh = b.midHigh := BitVec.eq_of_toNat_eq (by omega)
  have h3 : a.high = b.high := BitVec.eq_of_toNat_eq (by omega)
  cases a
  cases b
  simp_all

theorem sameWords_iff (s : CPU) (lhs rhs : Nat) :
    sameWords s lhs rhs ↔ ofLE (slotWords s lhs).bytes = ofLE (slotWords s rhs).bytes := by
  rw [ofLE_words, ofLE_words]
  constructor
  · intro same
    have words : slotWords s lhs = slotWords s rhs := by
      simpa only [sameWords, slotWords, memoryWords, localWord, Words.mk.injEq,
        BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.reduceAdd] using same
    rw [words]
  · intro eq
    have words := words_injective _ _ eq
    simpa only [sameWords, slotWords, memoryWords, localWord, Words.mk.injEq,
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.reduceAdd] using words

set_option maxHeartbeats 1400000 in
theorem zeroWords_iff (s : CPU) : zeroWords s ↔ ofLE (slotWords s 96).bytes = 0 := by
  rw [ofLE_words]
  let z : Words := ⟨0#64, 0#64, 0#64, 0#64⟩
  have zValue : z.value = 0 := by decide +kernel
  rw [← zValue]
  constructor
  · intro same
    have words : slotWords s 96 = z := by
      simpa only [zeroWords, slotWords, memoryWords, localWord, z, Words.mk.injEq,
        BitVec.add_assoc, BitVec.reduceAdd] using same
    rw [words]
  · intro eq
    have words := words_injective _ _ eq
    simpa only [zeroWords, slotWords, memoryWords, localWord, z, Words.mk.injEq,
      BitVec.add_assoc, BitVec.reduceAdd] using words

theorem slotWords_parity (s : CPU) (offset : Nat) :
    (ofLE (slotWords s offset).bytes) % 2 = (localWord s offset).toNat % 2 := by
  rw [ofLE_words]
  simp only [Words.value, B, Nat.reducePow, slotWords, memoryWords, localWord]
  omega

end Crypto.Ed25519.PointDecode.RISCV64
