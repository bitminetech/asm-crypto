import Proofs.Ed25519PointEncode.ARM64Entry

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Words wordBytes)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open EthLib.Base.ByteOrder (toLE)

private theorem wordByte (m : Arm64.Memory) (p : Word) (i : Fin 8) :
    (wordBytes (m.read64 p))[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) := by
  have eq := congrArg UInt8.ofBitVec (read64_byte m p i)
  simpa only [wordBytes, toLE, Vector.getElem_ofFn] using eq

set_option maxHeartbeats 3000000 in
theorem readWords_byte (m : Arm64.Memory) (p : Word) (i : Fin 32) :
    (readWords m p).bytes[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) := by
  have hi := i.isLt
  unfold Words.bytes readWords
  by_cases low : i.val < 8
  · rw [Vector.getElem_append_left low]
    exact wordByte m p ⟨i.val, low⟩
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    by_cases midLow : i.val < 16
    · rw [Vector.getElem_append_left (by omega)]
      have offset : p + BitVec.ofNat 64 i.val = p + 8#64 + BitVec.ofNat 64 (i.val - 8) := by
        rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [offset]
      exact wordByte m (p + 8#64) ⟨i.val - 8, by omega⟩
    · rw [Vector.getElem_append_right (by omega) (by omega)]
      by_cases midHigh : i.val < 24
      · rw [Vector.getElem_append_left (by omega)]
        have index : i.val - 8 - 8 = i.val - 16 := by omega
        have offset : p + BitVec.ofNat 64 i.val = p + 16#64 + BitVec.ofNat 64 (i.val - 16) := by
          rw [BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
          congr 2
          omega
        rw [offset]
        simpa only [index] using wordByte m (p + 16#64) ⟨i.val - 16, by omega⟩
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        have index : i.val - 8 - 8 - 8 = i.val - 24 := by omega
        have offset : p + BitVec.ofNat 64 i.val = p + 24#64 + BitVec.ofNat 64 (i.val - 24) := by
          rw [BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
          congr 2
          omega
        rw [offset]
        simpa only [index] using wordByte m (p + 24#64) ⟨i.val - 24, by omega⟩

theorem coordinateAt (s : State) (i : Fin 4) :
    coordinate (pointAt s) i =
      (readWords s.mem ((inputRegion s).base + BitVec.ofNat 64 (i.val * 32))).bytes := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, coordinate, Vector.getElem_ofFn, BitVec.ofNat_add]
  rw [← BitVec.add_assoc]
  exact (readWords_byte _ _ ⟨j, hj⟩).symm

end Crypto.Ed25519.PointEncode.ARM64
