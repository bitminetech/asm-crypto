import Proofs.ARM64.SHAReturn

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.ARM64.Imported (read8_write64_outside_ne write64_byte address_delta)

private theorem offset_neq (p : BitVec 64) (i j : Nat) (hi : i < 32) (hj : j < 32) (ne : i ≠ j) :
    p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  intro bad
  have eq := congrArg (fun x => (x - p).toNat) bad
  simp only [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eq
  exact ne eq

private theorem write128_byte (m : Arm64.Memory) (p : BitVec 64) (v : BitVec 128) (i : Fin 16) :
    (m.write128 p v).read8 (p + BitVec.ofNat 64 i.val) = v.extractLsb' (8 * i.val) 8 := by
  unfold Arm64.Memory.write128
  by_cases lo : i.val < 8
  · have outside (j : Fin 8) :
        p + BitVec.ofNat 64 i.val ≠ (p + 8#64) + BitVec.ofNat 64 j.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := j.isLt
      exact offset_neq p _ _ (by omega) (by omega) (by omega)
    rw [read8_write64_outside_ne _ _ _ _ outside, write64_byte _ _ _ ⟨i.val,lo⟩]
    exact BitVec.extractLsb'_extractLsb'_of_le (by have := i.isLt; omega)
  · let j : Fin 8 := ⟨i.val - 8, by have := i.isLt; omega⟩
    have eq : p + BitVec.ofNat 64 i.val = p + 8#64 + BitVec.ofNat 64 j.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun n => p + BitVec.ofNat 64 n) (by dsimp [j]; omega)
    rw [eq, write64_byte]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    have inside : 8 * j.val + k < 64 := by have := j.isLt; omega
    simp only [inside, decide_true, Bool.true_and]
    rw [show 64 + (8 * j.val + k) = 8 * i.val + k by dsimp [j]; omega]

private theorem write128_outside (m : Arm64.Memory) (out p : BitVec 64) (d : BitVec 128)
    (outside : ∀ j, j < 16 → p ≠ out + BitVec.ofNat 64 j) :
    (m.write128 out d).read8 p = m.read8 p := by
  unfold Arm64.Memory.write128
  rw [read8_write64_outside_ne, read8_write64_outside_ne]
  · intro j; exact outside _ (by have := j.isLt; omega)
  · intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside _ (by have := j.isLt; omega)

private theorem digest_bytes_read (s : Arm64.State) (i : Fin 32) :
    (digestMemory s).read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      if i.val < 16 then (swapBlockLanes (s.readVReg128 0)).extractLsb' (8 * i.val) 8
      else (swapBlockLanes (s.readVReg128 1)).extractLsb' (8 * (i.val - 16)) 8 := by
  unfold digestMemory
  by_cases lo : i.val < 16
  · rw [if_pos lo, write128_outside, write128_byte _ _ _ ⟨i.val,lo⟩]
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_neq _ _ _ i.isLt (by omega) (by omega)
  · rw [if_neg lo]
    let j : Fin 16 := ⟨i.val - 16, by have := i.isLt; omega⟩
    have eq : s.readReg64 .x1 + BitVec.ofNat 64 i.val =
        s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 j.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun n => s.readReg64 .x1 + BitVec.ofNat 64 n) (by dsimp [j]; omega)
    rw [eq, write128_byte _ _ _ j]

private theorem packed_four_byte (a b c d : BitVec 32) (i : Fin 16) :
    (swapBlockLanes (pack4 a b c d)).extractLsb' (8 * i.val) 8 =
      (#v[a,b,c,d])[i.val / 4]!.extractLsb' (8 * (3 - i.val % 4)) 8 := by
  obtain ⟨l0,l1,l2,l3⟩ := four_lanes a b c d
  simp only [swapBlockLanes, l0,l1,l2,l3]
  unfold pack4 swap32
  rcases i with ⟨i, bound⟩
  interval_cases i <;>
    simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub]
  all_goals
    repeat' first
    | rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    | rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    simp only [BitVec.extractLsb'_eq_self, Nat.reduceAdd, Nat.reduceSub]
    rw [getElem!_pos _ _ (by decide)]
    rfl

private theorem packed_digest_byte (h : Crypto.Reference.WordModel.Hash) (i : Fin 32) :
    (if i.val < 16 then (swapBlockLanes (pack h).1).extractLsb' (8 * i.val) 8
      else (swapBlockLanes (pack h).2).extractLsb' (8 * (i.val - 16)) 8) =
    (h[i.val / 4]!).extractLsb' (8 * (3 - i.val % 4)) 8 := by
  by_cases low : i.val < 16
  · rw [if_pos low, show (pack h).1 = pack4 h[0] h[1] h[2] h[3] from rfl,
      packed_four_byte _ _ _ _ ⟨i.val,low⟩]
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp only [Fin.val_mk, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub] at * <;>
      repeat' rw [getElem!_pos _ _ (by decide)] <;> rfl
  · rw [if_neg low, show (pack h).2 = pack4 h[4] h[5] h[6] h[7] from rfl,
      packed_four_byte _ _ _ _ ⟨i.val-16,by have := i.isLt; omega⟩]
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp only [Fin.val_mk, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub] at * <;>
      repeat' rw [getElem!_pos _ _ (by decide)] <;> rfl

theorem output_bytes (s : Arm64.State) (data : ByteArray) (bound : data.size < 2^61)
    (lanes : (s.readVReg128 0, s.readVReg128 1) =
      pack (Crypto.Reference.WordModel.paddedSpecFold data
        ((Crypto.Reference.ByteLayout.implPaddedBytes data).size / 64))) :
    Crypto.ARM64.Imported.memoryBytes32 (digestMemory s) (s.readReg64 .x1) =
        (hash32 data).map UInt8.toBitVec := by
  rw [Crypto.Reference.WordModel.reference_digest_bytes data bound]
  apply Vector.ext
  intro i hi
  simp only [Crypto.ARM64.Imported.memoryBytes32, Crypto.Reference.WordModel.digestBytes, Vector.getElem_ofFn]
  rw [digest_bytes_read s ⟨i,hi⟩]
  have fst := congrArg Prod.fst lanes
  have snd := congrArg Prod.snd lanes
  change s.readVReg128 0 = _ at fst
  change s.readVReg128 1 = _ at snd
  rw [fst,snd]
  exact packed_digest_byte _ ⟨i,hi⟩

end Crypto.ARM64.SHA
