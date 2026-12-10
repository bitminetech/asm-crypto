import Proofs.BlsG1Uncompress.ARMInfinityBytes
import Proofs.BlsG1Uncompress.ARMInputCopy
import Proofs.BlsG2Compress.OutputMemory

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (Memory)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copyWords copied_word)
open Crypto.ARM64.Imported (read8_write8)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem read_word_bytes (m : Memory) (p : Address) : (readWords m p).bytes = readMemoryBytes m p := by
  apply Vector.ext
  intro i fits
  rw [readMemoryBytes, Vector.getElem_ofFn]
  exact Crypto.BlsG2Compress.byte_of_readWords m p ⟨i, fits⟩

theorem header_byte (m : Memory) (p : Address) : (readWords m p).bytes[0] = UInt8.ofBitVec (m.read8 p) := by
  simpa using Crypto.BlsG2Compress.byte_of_readWords m p (0 : Fin 48)

theorem copied_field (m : Memory) (destination source : Address) :
    readWords (copyWords m destination source 6) destination = readWords m source := by
  have w0 : (copyWords m destination source 6).read64 destination = m.read64 source := by
    simpa using copied_word m destination source 6 0 (by decide) (by decide)
  have w1 : (copyWords m destination source 6).read64 (destination + 8) = m.read64 (source + 8) :=
    copied_word m destination source 6 1 (by decide) (by decide)
  have w2 : (copyWords m destination source 6).read64 (destination + 16) = m.read64 (source + 16) :=
    copied_word m destination source 6 2 (by decide) (by decide)
  have w3 : (copyWords m destination source 6).read64 (destination + 24) = m.read64 (source + 24) :=
    copied_word m destination source 6 3 (by decide) (by decide)
  have w4 : (copyWords m destination source 6).read64 (destination + 32) = m.read64 (source + 32) :=
    copied_word m destination source 6 4 (by decide) (by decide)
  have w5 : (copyWords m destination source 6).read64 (destination + 40) = m.read64 (source + 40) :=
    copied_word m destination source 6 5 (by decide) (by decide)
  simp only [readWords, w0, w1, w2, w3, w4, w5]

theorem masked_bytes (m : Memory) (p : Address) :
    (readWords (m.write8 p (m.read8 p &&& 0x1f)) p).bytes =
      (readWords m p).bytes.set 0 ((readWords m p).bytes[0] &&& 0x1f) := by
  rw [read_word_bytes, read_word_bytes]
  apply Vector.ext
  intro i fit
  by_cases zero : i = 0
  · subst i
    apply UInt8.toBitVec_inj.mp
    simp [readMemoryBytes, read8_write8]
  · have off : BitVec.ofNat 64 i ≠ 0#64 := by
      intro same
      have val := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at val
      exact zero val
    rw [Vector.getElem_set_ne (by decide : 0 < 48) fit (by omega : 0 ≠ i)]
    simp [readMemoryBytes, read8_write8, off]

theorem masked_input (m : Memory) (destination source : Address) :
    (readWords ((copyWords m destination source 6).write8 destination
      ((copyWords m destination source 6).read8 destination &&& 0x1f)) destination).bytes =
      (readWords m source).bytes.set 0 ((readWords m source).bytes[0] &&& 0x1f) := by
  rw [masked_bytes, copied_field]

end Crypto.BlsG1Uncompress.ARM64
