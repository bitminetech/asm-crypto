import Proofs.Poly1305.Words
import Proofs.ChaCha20.BlockMemory

namespace Crypto.Poly1305

open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.ChaCha20Poly1305 (clampR)

private theorem append_value {n k : Nat} (high : BitVec n) (low : BitVec k) :
    (high ++ low).toNat = 2 ^ k * high.toNat + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm high.toNat]

theorem read128_le (m : Arm64.Memory) (p : Word) :
    ofLE (readBytes m p 16) = (m.read64 (p + 8#64) ++ m.read64 p).toNat := by
  simp only [ofLE, readBytes, ← Array.foldr_toList, Vector.toArray_ofFn, Array.toList_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, Fin.val_succ, Fin.val_zero,
    UInt8.toNat_ofBitVec, Arm64.Memory.read64, ← BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_zero, Nat.reduceAdd, Nat.reduceMul]
  repeat' rw [append_value]
  ring

theorem read128_words (m : Arm64.Memory) (p : Word) :
    ofLE (readBytes m p 16) = packWords (m.read64 p) (m.read64 (p + 8#64)) := by
  rw [read128_le, append_value]
  simp only [packWords, radix, Nat.add_comm]

theorem read128_encode (m : Arm64.Memory) (p : Word) :
    readBytes m p 16 = EthLib.Base.ByteOrder.toLE 16 (ofLE (readBytes m p 16)) := by
  rw [read128_le]
  apply Vector.ext
  intro i hi
  simp only [readBytes, EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  change m.read8 (p + BitVec.ofNat 64 i) = ((m.read64 (p + 8#64) ++ m.read64 p).extractLsb' (8 * i) 8)
  have readByte := Crypto.HMACSHA256.ARM64.read64_byte m
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitBound
  by_cases lo : i < 8
  · rw [← readByte p ⟨i, lo⟩]
    simp only [BitVec.getLsbD_extractLsb', bitBound, decide_true, Bool.true_and, Fin.val_mk]
    rw [BitVec.getLsbD_append, if_pos (show 8 * i + bit < 64 by omega)]
  · let k : Fin 8 := ⟨i - 8, by omega⟩
    have offset : p + BitVec.ofNat 64 i = p + 8#64 + BitVec.ofNat 64 k.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [k]
      omega
    rw [offset, ← readByte (p + 8#64) k]
    simp only [BitVec.getLsbD_extractLsb', bitBound, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_neg (show ¬8 * i + bit < 64 by omega)]
    congr 1
    dsimp [k]
    omega

private theorem masked_halves (lo hi : Word) :
    packWords (clampLow lo) (clampHigh hi) =
      (hi ++ lo).toNat &&& 0x0ffffffc0ffffffc0ffffffc0fffffff := by
  unfold packWords radix clampLow clampHigh
  rw [Nat.add_comm, ← append_value]
  rw [← BitVec.and_append, BitVec.toNat_and]
  rfl

theorem readKeyWords_clamp (m : Arm64.Memory) (p : Word) :
    packWords (clampLow (readKeyWords m p).low) (clampHigh (readKeyWords m p).high) =
      clampR (readBytes m p 32) := by
  rw [masked_halves]
  have bytes : (Vector.ofFn fun i : Fin 16 => (readBytes m p 32)[i.val]'(by omega)) =
      readBytes m p 16 := by
    apply Vector.ext
    intro i hi
    simp [readBytes]
  rw [clampR, bytes, read128_le]
  rfl

theorem readKeyWords_addend (m : Arm64.Memory) (p : Word) :
    packWords (readKeyWords m p).addLo (readKeyWords m p).addHi =
      ofLE (Vector.ofFn fun i : Fin 16 => (readBytes m p 32)[16 + i.val]'(by omega)) := by
  have bytes : (Vector.ofFn fun i : Fin 16 => (readBytes m p 32)[16 + i.val]'(by omega)) =
      readBytes m (p + 16#64) 16 := by
    apply Vector.ext
    intro i hi
    simp [readBytes, BitVec.ofNat_add, BitVec.add_assoc]
  rw [bytes, read128_le, append_value]
  simp [packWords, radix, readKeyWords, BitVec.add_assoc, Nat.add_comm]

/-- The accumulator starts at zero. The clamped multiplier and the addend
give the pinned Poly1305 tag for every possible continuation of this state. -/
def InitializedEthLib (key : EthLib.Cryptography.ChaCha20Poly1305.Key) (r s : Nat) : Prop :=
  r = clampR key ∧
  s = ofLE (Vector.ofFn fun i : Fin 16 => key[16 + i.val]'(by omega)) ∧
  ∀ message : ByteArray,
    EthLib.Base.ByteOrder.toLE 16
      (EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator r message + s) =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305 key message

theorem initialized_ethlib (key : EthLib.Cryptography.ChaCha20Poly1305.Key) (r s : Nat)
    (clamp : r = clampR key)
    (addend : s = ofLE (Vector.ofFn fun i : Fin 16 => key[16 + i.val]'(by omega))) :
    InitializedEthLib key r s := by
  refine ⟨clamp, addend, ?_⟩
  intro message
  rw [clamp, addend]
  rfl

end Crypto.Poly1305
