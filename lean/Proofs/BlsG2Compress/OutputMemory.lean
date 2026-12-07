import Proofs.BlsFpNeg.ARM64Serial
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsG2Compress

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X25519.Add (wordBytes)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 8000000 in
private theorem byte_of_readWord (m : Arm64.Memory) (p : Address) (i : Fin 8) :
    (wordBytes (m.read64 p))[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) := by
  rw [← Crypto.HMACSHA256.ARM64.read64_byte m p i]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp only [wordBytes, toLE, Vector.getElem_ofFn, UInt8.toBitVec_ofNat', BitVec.toNat_ofNat,
    BitVec.extractLsb'_toNat, UInt8.toBitVec_ofBitVec]

set_option maxRecDepth 19000 in
set_option maxHeartbeats 11000000 in
theorem byte_of_readWords (m : Arm64.Memory) (p : Address) (i : Fin 48) :
    (readWords m p).bytes[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) := by
  have offset (n : Nat) (fits : n ≤ i.val) :
      p + BitVec.ofNat 64 n + BitVec.ofNat 64 (i.val - n) = p + BitVec.ofNat 64 i.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  have limit := i.isLt
  unfold Words.bytes readWords
  by_cases h0 : i.val < 8
  · rw [Vector.getElem_append_left h0]
    exact byte_of_readWord m p ⟨i.val, h0⟩
  rw [Vector.getElem_append_right _ (by omega)]
  by_cases h1 : i.val < 16
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 8 (by omega)] using byte_of_readWord m (p + 8#64) ⟨i.val-8, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h2 : i.val < 24
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 16 (by omega)] using byte_of_readWord m (p + 16#64) ⟨i.val-16, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h3 : i.val < 32
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 24 (by omega)] using byte_of_readWord m (p + 24#64) ⟨i.val-24, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h4 : i.val < 40
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 32 (by omega)] using byte_of_readWord m (p + 32#64) ⟨i.val-32, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  simpa only [offset 40 (by omega)] using byte_of_readWord m (p + 40#64) ⟨i.val-40, by omega⟩

def outputBytes (m : Arm64.Memory) (p : Address) : Vector UInt8 96 :=
  Vector.ofFn (fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)))

theorem output_halves (m : Arm64.Memory) (p : Address) :
    outputBytes m p = (readWords m p).bytes.append (readWords m (p + 48#64)).bytes := by
  apply Vector.ext
  intro i bound
  rw [outputBytes, Vector.getElem_ofFn]
  change UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i)) =
    (HAppend.hAppend (readWords m p).bytes (readWords m (p + 48#64)).bytes : Vector UInt8 96)[i]
  by_cases head : i < 48
  · rw [Vector.getElem_append_left head, byte_of_readWords _ _ ⟨i, head⟩]
  · rw [Vector.getElem_append_right _ (by omega), byte_of_readWords _ _ ⟨i - 48, by omega⟩]
    have address : p + 48#64 + BitVec.ofNat 64 (i - 48) = p + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [address]

end Crypto.BlsG2Compress
