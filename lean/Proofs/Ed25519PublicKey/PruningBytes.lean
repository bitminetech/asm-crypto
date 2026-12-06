import Proofs.Ed25519PublicKey.ScalarSchedule
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Ed25519.PublicKey

open EthLib.Base.ByteOrder (ofLE toLE ofLE_lt toLE_ofLE toLE_eq_div)

def pruneByte (i : Fin 32) (b : BitVec 8) : BitVec 8 :=
  if i.val = 0 then b &&& 0xf8#8
  else if i.val = 31 then (b &&& 0x7f#8) ||| 0x40#8
  else b

def prunedBytes (digest : Vector UInt8 64) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (pruneByte i (digestLowerHalf digest)[i.val].toBitVec)

private def prunedWord (v : BitVec 256) : BitVec 256 :=
  0x4000000000000000000000000000000000000000000000000000000000000000#256 +
    (((v >>> 3).setWidth 251).setWidth 256 <<< 3)

private theorem prunedWord_nat (v : BitVec 256) :
    (prunedWord v).toNat = 2 ^ 254 + 8 * ((v.toNat / 8) % 2 ^ 251) := by
  rw [prunedWord, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have keep : (v.toNat / 8 % 2 ^ 251) % 2 ^ 256 = v.toNat / 8 % 2 ^ 251 :=
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))
  rw [keep, Nat.shiftLeft_eq]
  have fitting : v.toNat / 8 % 2 ^ 251 < 2 ^ 251 := Nat.mod_lt _ (by decide)
  change (2^254 + (v.toNat / 8 % 2^251 * 8) % 2^256) % 2^256 =
    2^254 + 8 * (v.toNat / 8 % 2^251)
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 8 % 2^251 * 8 < 2^256), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem prunedWord_mask (v : BitVec 256) :
    prunedWord v =
      (v &&& 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8#256) |||
        0x4000000000000000000000000000000000000000000000000000000000000000#256 := by
  let bit := 0x4000000000000000000000000000000000000000000000000000000000000000#256
  let mask := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8#256
  let shifted : BitVec 256 := (((v >>> 3).setWidth 251).setWidth 256 <<< 3)
  have bit_at (i : Fin 256) : bit.getLsbD i.val = decide (i.val = 254) :=
    (by decide +kernel : ∀ j : Fin 256, bit.getLsbD j.val = decide (j.val = 254)) i
  have mask_at (i : Fin 256) : mask.getLsbD i.val = decide (3 ≤ i.val ∧ i.val < 255) :=
    (by decide +kernel : ∀ j : Fin 256, mask.getLsbD j.val = decide (3 ≤ j.val ∧ j.val < 255)) i
  have shifted_at (i : Nat) (fits : i < 256) :
      shifted.getLsbD i = (decide (3 ≤ i ∧ i < 254) && v.getLsbD i) := by
    simp only [shifted, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases lo : i < 3
    · simp [lo, show ¬(3 ≤ i ∧ i < 254) by omega]
    · have exactIndex : i - 3 + 3 = i := by omega
      have less : i - 3 < 256 := by omega
      by_cases hi : i < 254
      · have front : i - 3 < 251 := by omega
        simp [lo, hi, fits, less, front, show 3 ≤ i by omega]
      · have front : ¬i - 3 < 251 := by omega
        simp [lo, hi, fits, less, front]
  have disjoint : bit &&& shifted = 0#256 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i fits
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, show bit.getLsbD i = _ from bit_at ⟨i, fits⟩,
      shifted_at i fits]
    by_cases hi : i = 254 <;> simp [hi]
  change bit + shifted = (v &&& mask) ||| bit
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  apply BitVec.eq_of_getLsbD_eq
  intro i fits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, shifted_at i fits,
    show bit.getLsbD i = _ from bit_at ⟨i, fits⟩, show mask.getLsbD i = _ from mask_at ⟨i, fits⟩]
  by_cases exactBit : i = 254
  · simp [exactBit]
  · have same : (3 ≤ i ∧ i < 254) ↔ (3 ≤ i ∧ i < 255) := by omega
    simp [exactBit, same, Bool.and_comm]


private theorem prunedWord_byte (v : BitVec 256) (i : Fin 32) :
    (prunedWord v).extractLsb' (8 * i.val) 8 = pruneByte i (v.extractLsb' (8 * i.val) 8) := by
  have masks : ∀ j : Fin 32,
      (0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8#256).extractLsb'
        (8 * j.val) 8 = (if j.val = 0 then 0xf8#8 else if j.val = 31 then 0x7f#8 else 0xff#8) ∧
      (0x4000000000000000000000000000000000000000000000000000000000000000#256).extractLsb'
        (8 * j.val) 8 = (if j.val = 31 then 0x40#8 else 0#8) := by decide +kernel
  rw [prunedWord_mask, BitVec.extractLsb'_or, BitVec.extractLsb'_and, (masks i).1, (masks i).2]
  by_cases first : i.val = 0
  · simp [pruneByte, first]
  · by_cases last : i.val = 31
    · simp [pruneByte, last]
    · have keep (x : BitVec 8) : x &&& 255#8 = x := by exact BitVec.and_allOnes
      simp [pruneByte, first, last, keep]

private theorem toLE_byte (word : BitVec 256) (i : Fin 32) :
    (toLE 32 word.toNat)[i.val].toBitVec = word.extractLsb' (8 * i.val) 8 := by
  simp only [toLE, Vector.getElem_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prunedBytes_ofRaw (digest : Vector UInt8 64) (word out : BitVec 256)
    (correct : out = prunedWord word) (lower : toLE 32 word.toNat = digestLowerHalf digest) :
    prunedBytes digest = toLE 32 out.toNat := by
  apply Vector.ext
  intro j fit
  apply UInt8.toBitVec_inj.mp
  simp only [prunedBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  let i : Fin 32 := ⟨j, fit⟩
  have inByte : (digestLowerHalf digest)[j].toBitVec = word.extractLsb' (8 * j) 8 :=
    (congrArg (fun v : Vector UInt8 32 => v[j].toBitVec) lower.symm).trans (toLE_byte word i)
  have outByte : (toLE 32 out.toNat)[j].toBitVec = out.extractLsb' (8 * j) 8 := toLE_byte out i
  rw [inByte, outByte, correct]
  exact (prunedWord_byte word i).symm

theorem prunedBytes_reference (digest : Vector UInt8 64) :
    prunedBytes digest = toLE 32 (pruneScalar digest) := by
  let raw := ofLE (digestLowerHalf digest)
  let word := BitVec.ofNat 256 raw
  have fit : raw < 2^256 := ofLE_lt _
  have input : word.toNat = raw := by
    change (BitVec.ofNat 256 raw).toNat = raw
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have pruned : (prunedWord word).toNat = pruneScalar digest := by
    rw [prunedWord_nat, input]
    rfl
  have lower : toLE 32 word.toNat = digestLowerHalf digest := by
    rw [input]
    exact toLE_ofLE _
  exact (prunedBytes_ofRaw digest word (prunedWord word) rfl lower).trans (congrArg (toLE 32) pruned)

theorem prunedBytes_value (digest : Vector UInt8 64) :
    ofLE (prunedBytes digest) = pruneScalar digest := by
  rw [prunedBytes_reference, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt ((pruneScalar_bounds digest).2.trans (by decide))

end Crypto.Ed25519.PublicKey
