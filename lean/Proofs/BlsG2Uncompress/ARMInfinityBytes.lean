import Proofs.BlsG2Uncompress.ARMEntry
import Reference.BlsG2Uncompress

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (Memory)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (tailAllZero)

private theorem all_true (n : Nat) (f : (i : Nat) → i < n → Bool) :
    n.all f = true ↔ ∀ i h, f i h = true := by
  rw [Nat.all_eq_finRange_all, List.all_eq_true]
  constructor
  · intro all i h
    exact all (⟨i, h⟩ : Fin n) (List.mem_finRange _)
  · intro all i _
    exact all i.val i.isLt

private theorem widen_zero {n : Nat} (value : BitVec n) (fits : n ≤ 64) :
    value.zeroExtend 64 = 0#64 ↔ value = 0#n := by
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have same := congrArg BitVec.toNat equal
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le fits] using same
  · rintro rfl
    simp [BitVec.zeroExtend]

private theorem widen8_zero (value : BitVec 8) : value.zeroExtend 64 = 0#64 ↔ value = 0#8 :=
  widen_zero value (by decide)

private theorem widen16_zero (value : BitVec 16) : value.zeroExtend 64 = 0#64 ↔ value = 0#16 :=
  widen_zero value (by decide)

private theorem widen32_zero (value : BitVec 32) : value.zeroExtend 64 = 0#64 ↔ value = 0#32 :=
  widen_zero value (by decide)

private theorem append_zero {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    hi ++ lo = 0#(n + m) ↔ hi = 0#n ∧ lo = 0#m := by
  constructor
  · intro equal
    have high := congrArg (BitVec.extractLsb' m n) equal
    have low := congrArg (BitVec.extractLsb' 0 m) equal
    exact ⟨by simpa [BitVec.extractLsb'_append_eq_left] using high,
      by simpa [BitVec.extractLsb'_append_eq_right] using low⟩
  · rintro ⟨rfl, rfl⟩
    exact BitVec.zero_append_zero

private theorem append_8_zero (hi : BitVec 8) (byte : BitVec 8) :
    hi ++ byte = 0#16 ↔ hi = 0#8 ∧ byte = 0#8 := append_zero hi byte

private theorem append_16_zero (hi : BitVec 16) (byte : BitVec 8) :
    hi ++ byte = 0#24 ↔ hi = 0#16 ∧ byte = 0#8 := append_zero hi byte

private theorem append_24_zero (hi : BitVec 24) (byte : BitVec 8) :
    hi ++ byte = 0#32 ↔ hi = 0#24 ∧ byte = 0#8 := append_zero hi byte

private theorem append_32_zero (hi : BitVec 32) (byte : BitVec 8) :
    hi ++ byte = 0#40 ↔ hi = 0#32 ∧ byte = 0#8 := append_zero hi byte

private theorem append_40_zero (hi : BitVec 40) (byte : BitVec 8) :
    hi ++ byte = 0#48 ↔ hi = 0#40 ∧ byte = 0#8 := append_zero hi byte

private theorem append_48_zero (hi : BitVec 48) (byte : BitVec 8) :
    hi ++ byte = 0#56 ↔ hi = 0#48 ∧ byte = 0#8 := append_zero hi byte

private theorem append_56_zero (hi : BitVec 56) (byte : BitVec 8) :
    hi ++ byte = 0#64 ↔ hi = 0#56 ∧ byte = 0#8 := append_zero hi byte

def readMemoryBytes (m : Memory) (p : BitVec 64) : Crypto.BlsG2Uncompress.Input :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))

private theorem tail_predicate (m : Memory) (p : BitVec 64) :
    tailAllZero (packBytes (readMemoryBytes m p)) 1 = true ↔
      ∀ i : Fin 95, m.read8 (p + BitVec.ofNat 64 (i.val + 1)) = 0 := by
  rw [Fin.forall_iff]
  have fact : (packBytes (readMemoryBytes m p)).size - 1 = 95 := by simp [packBytes, readMemoryBytes, ByteArray.size]
  unfold tailAllZero
  rw [all_true]
  have bytes : ∀ (i : Nat) (h : i < (packBytes (readMemoryBytes m p)).size - 1),
      ((packBytes (readMemoryBytes m p))[1 + i]'(by omega) == 0) = true ↔
      m.read8 (p + BitVec.ofNat 64 (i + 1)) = 0 := by
    intro i h
    simp [packBytes, readMemoryBytes, Vector.toArray_ofFn, Nat.add_comm i 1, ← UInt8.toBitVec_inj]
  have tail : (∀ (i : Nat) (h : i < (packBytes (readMemoryBytes m p)).size - 1),
      ((packBytes (readMemoryBytes m p))[1 + i]'(by omega) == 0) = true) ↔
      ∀ i, i < 95 → m.read8 (p + BitVec.ofNat 64 (i + 1)) = 0 := by
    constructor
    · intro all i inside
      have h : i < (packBytes (readMemoryBytes m p)).size - 1 := fact.symm ▸ inside
      exact (bytes i h).mp (all i h)
    · intro all i h
      exact (bytes i h).mpr (all i (fact ▸ h))
  exact tail

def tailValue (m : Memory) (p : BitVec 64) : BitVec 64 :=
  (m.read8 (p + 1)).zeroExtend 64 ||| (m.read16 (p + 2)).zeroExtend 64 |||
    (m.read32 (p + 4)).zeroExtend 64 |||
    m.read64 (p + 8) ||| m.read64 (p + 16) ||| m.read64 (p + 24) |||
    m.read64 (p + 32) ||| m.read64 (p + 40) ||| m.read64 (p + 48) |||
    m.read64 (p + 56) ||| m.read64 (p + 64) ||| m.read64 (p + 72) |||
    m.read64 (p + 80) ||| m.read64 (p + 88)

private theorem fold_words (m : Memory) (p : BitVec 64) :
    tailValue m p = 0#64 ↔
    m.read8 (p + 1) = 0#8 ∧ m.read16 (p + 2) = 0#16 ∧ m.read32 (p + 4) = 0#32 ∧
    m.read64 (p + 8) = 0#64 ∧ m.read64 (p + 16) = 0#64 ∧ m.read64 (p + 24) = 0#64 ∧
    m.read64 (p + 32) = 0#64 ∧ m.read64 (p + 40) = 0#64 ∧ m.read64 (p + 48) = 0#64 ∧
    m.read64 (p + 56) = 0#64 ∧ m.read64 (p + 64) = 0#64 ∧ m.read64 (p + 72) = 0#64 ∧
    m.read64 (p + 80) = 0#64 ∧ m.read64 (p + 88) = 0#64 := by
  simp only [tailValue, BitVec.or_eq_zero_iff, widen8_zero, widen16_zero, widen32_zero, and_assoc]

private theorem read16_zero (m : Memory) (p : BitVec 64) : m.read16 p = 0#16 ↔
    ∀ i : Fin 2, m.read8 (p + BitVec.ofNat 64 i.val) = 0#8 := by
  simp only [Memory.read16, append_8_zero, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd, BitVec.add_zero, and_true]
  tauto

private theorem read32_zero (m : Memory) (p : BitVec 64) : m.read32 p = 0#32 ↔
    ∀ i : Fin 4, m.read8 (p + BitVec.ofNat 64 i.val) = 0#8 := by
  simp only [Memory.read32, append_8_zero, append_16_zero, append_24_zero, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd, BitVec.add_zero, and_true, and_assoc]
  tauto

private theorem read64_zero (m : Memory) (p : BitVec 64) : m.read64 p = 0#64 ↔
    ∀ i : Fin 8, m.read8 (p + BitVec.ofNat 64 i.val) = 0#8 := by
  simp only [Memory.read64, append_8_zero, append_16_zero, append_24_zero, append_32_zero,
    append_40_zero, append_48_zero, append_56_zero, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd, BitVec.add_zero, and_true, and_assoc]
  tauto

private theorem address_add (p : BitVec 64) (base i : Nat) :
    p + BitVec.ofNat 64 base + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (base + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem from_chunk (m : Memory) (p : BitVec 64) (base width offset : Nat)
    (lower : base ≤ offset) (upper : offset < base + width)
    (zero : ∀ i : Fin width, m.read8 (p + BitVec.ofNat 64 base + BitVec.ofNat 64 i.val) = 0#8) :
    m.read8 (p + BitVec.ofNat 64 offset) = 0#8 := by
  have one := zero ⟨offset - base, by omega⟩
  rw [address_add, show base + (offset - base) = offset by omega] at one
  exact one

private theorem to_chunk (m : Memory) (p : BitVec 64) (base width : Nat)
    (lower : 1 ≤ base) (upper : base + width ≤ 96)
    (zero : ∀ i : Fin 95, m.read8 (p + BitVec.ofNat 64 (i.val + 1)) = 0#8) (i : Fin width) :
    m.read8 (p + BitVec.ofNat 64 base + BitVec.ofNat 64 i.val) = 0#8 := by
  rw [address_add]
  have bound := i.isLt
  have one := zero ⟨base + i.val - 1, by omega⟩
  rw [show base + i.val - 1 + 1 = base + i.val by omega] at one
  exact one

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3500000 in
private theorem tail_fold (m : Memory) (p : BitVec 64) :
    tailValue m p = 0#64 ↔ ∀ i : Fin 95, m.read8 (p + BitVec.ofNat 64 (i.val + 1)) = 0#8 := by
  rw [fold_words, read16_zero, read32_zero]
  repeat rw [read64_zero]
  constructor
  · rintro ⟨at1, at2, at4, at8, at16, at24, at32, at40, at48, at56, at64, at72, at80, at88⟩ i
    have bound := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]
      exact at1
    by_cases h2 : i.val < 3
    · exact from_chunk m p 2 2 _ (by omega) (by omega) at2
    by_cases h4 : i.val < 7
    · exact from_chunk m p 4 4 _ (by omega) (by omega) at4
    by_cases h8 : i.val < 15
    · exact from_chunk m p 8 8 _ (by omega) (by omega) at8
    by_cases h16 : i.val < 23
    · exact from_chunk m p 16 8 _ (by omega) (by omega) at16
    by_cases h24 : i.val < 31
    · exact from_chunk m p 24 8 _ (by omega) (by omega) at24
    by_cases h32 : i.val < 39
    · exact from_chunk m p 32 8 _ (by omega) (by omega) at32
    by_cases h40 : i.val < 47
    · exact from_chunk m p 40 8 _ (by omega) (by omega) at40
    by_cases h48 : i.val < 55
    · exact from_chunk m p 48 8 _ (by omega) (by omega) at48
    by_cases h56 : i.val < 63
    · exact from_chunk m p 56 8 _ (by omega) (by omega) at56
    by_cases h64 : i.val < 71
    · exact from_chunk m p 64 8 _ (by omega) (by omega) at64
    by_cases h72 : i.val < 79
    · exact from_chunk m p 72 8 _ (by omega) (by omega) at72
    by_cases h80 : i.val < 87
    · exact from_chunk m p 80 8 _ (by omega) (by omega) at80
    exact from_chunk m p 88 8 _ (by omega) (by omega) at88
  · intro all
    exact ⟨all ⟨0, by decide⟩,
      to_chunk m p 2 2 (by decide) (by decide) all,
      to_chunk m p 4 4 (by decide) (by decide) all,
      to_chunk m p 8 8 (by decide) (by decide) all,
      to_chunk m p 16 8 (by decide) (by decide) all,
      to_chunk m p 24 8 (by decide) (by decide) all,
      to_chunk m p 32 8 (by decide) (by decide) all,
      to_chunk m p 40 8 (by decide) (by decide) all,
      to_chunk m p 48 8 (by decide) (by decide) all,
      to_chunk m p 56 8 (by decide) (by decide) all,
      to_chunk m p 64 8 (by decide) (by decide) all,
      to_chunk m p 72 8 (by decide) (by decide) all,
      to_chunk m p 80 8 (by decide) (by decide) all,
      to_chunk m p 88 8 (by decide) (by decide) all⟩

theorem tail_value_eq (m : Memory) (p : BitVec 64) :
    tailValue m p = 0 ↔ tailAllZero (packBytes (readMemoryBytes m p)) 1 = true :=
  (tail_fold m p).trans (tail_predicate m p).symm

#print axioms tail_value_eq

end Crypto.BlsG2Uncompress.ARM64
