import Proofs.SHA512Blocks.Layout
import Proofs.ChaCha20.BlockMemory
import Mathlib.Tactic.Ring
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.SHA512Blocks

open Crypto.ChaCha20 (readBytes)
open Crypto.Reference.SHA512Block (State Word)
open Crypto.Reference.SHA512Blocks (readState writeState)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE toLE_ofLE)

private theorem append_value {n k : Nat} (high : BitVec n) (low : BitVec k) :
    (high ++ low).toNat = 2 ^ k * high.toNat + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm high.toNat]

theorem read64_ofLE (m : Arm64.Memory) (p : Word) :
    BitVec.ofNat 64 (ofLE (readBytes m p 8)) = m.read64 p := by
  have eq : ofLE (readBytes m p 8) = (m.read64 p).toNat := by
    simp only [ofLE, readBytes, ← Array.foldr_toList, Vector.toArray_ofFn, Array.toList_ofFn,
      List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, Fin.val_succ, Fin.val_zero,
      UInt8.toNat_ofBitVec, Arm64.Memory.read64, ← BitVec.ofNat_add,
      BitVec.add_assoc, BitVec.add_zero, Nat.reduceAdd, Nat.reduceMul]
    repeat' rw [append_value]
    ring
  simp [eq]

theorem count_read64 (m : Arm64.Memory) (p : Word) (count : Word)
    (bytes : ∀ i : Fin 8, m.read8 (p + BitVec.ofNat 64 i.val) = (toLE 8 count.toNat)[i].toBitVec) :
    m.read64 p = count := by
  have same : readBytes m p 8 = toLE 8 count.toNat := by
    apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn]
    exact UInt8.toBitVec_inj.mp (by simpa only [UInt8.toBitVec_ofBitVec] using bytes ⟨i, hi⟩)
  rw [← read64_ofLE, same, ofLE_toLE]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have fit := count.isLt
  change count.toNat % 2 ^ 64 % 2 ^ 64 = count.toNat
  simp only [Nat.mod_mod, Nat.mod_eq_of_lt fit]

private theorem stateWord (state : Vector UInt8 64) (i : Fin 8) :
    (readState state).words.get i =
      BitVec.ofNat 64 (ofLE (Vector.ofFn fun j : Fin 8 => state[8 * i.val + j.val]!)) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    have h := i.isLt
    have vals : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    rcases vals with h | h | h | h | h | h | h | h
    all_goals simp [Fin.ext_iff, h] <;> decide
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem state_read64 (m : Arm64.Memory) (p : Word) (state : Vector UInt8 64)
    (bytes : ∀ i : Fin 64, m.read8 (p + BitVec.ofNat 64 i.val) = state[i].toBitVec)
    (i : Fin 8) :
    (readState state).words.get i = m.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
  have same : (Vector.ofFn (fun j : Fin 8 => state[8 * i.val + j.val]!)) =
      readBytes m (p + BitVec.ofNat 64 (8 * i.val)) 8 := by
    apply Vector.ext
    intro j hj
    have within : 8 * i.val + j < 64 := by have := i.isLt; omega
    simp only [readBytes, Vector.getElem_ofFn, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [getElem!_pos state (8 * i.val + j) within]
    apply UInt8.toBitVec_inj.mp
    simpa only [UInt8.toBitVec_ofBitVec] using (bytes ⟨8 * i.val + j, within⟩).symm
  rw [stateWord, same, read64_ofLE]

end Crypto.SHA512Blocks
