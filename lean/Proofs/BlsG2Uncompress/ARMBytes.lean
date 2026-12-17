import Proofs.BlsG2Uncompress.ARMInfinityBytes
import Proofs.BlsG2Uncompress.ReferenceAgreement
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.ARM64.ImportedMemory
import Proofs.BlsG2Compress.OutputMemory

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (Memory)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copyWords copied_word)
open Crypto.ARM64.Imported (read8_write8)

theorem copied_input (m : Memory) (destination source : BitVec 64) :
    readMemoryBytes (copyWords m destination source 12) destination = readMemoryBytes m source := by
  apply Vector.ext
  intro i fits
  let k : Fin 8 := ⟨i % 8, by omega⟩
  have atByte (mem : Memory) (p : BitVec 64) :
      mem.read8 (p + BitVec.ofNat 64 i) =
      (mem.read64 (p + BitVec.ofNat 64 (8 * (i / 8)))).extractLsb' (8 * k.val) 8 := by
    rw [Crypto.HMACSHA256.ARM64.read64_byte mem _ k, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (i / 8) + k.val = i by dsimp [k]; omega]
  simp only [readMemoryBytes, Vector.getElem_ofFn]
  rw [atByte _ destination, atByte m source, copied_word m destination source 12 (i / 8)
    (by omega) (by decide)]

private theorem halves (a b : FieldElement) :
    (a.append b).extract 0 48 = a ∧ (a.append b).extract 48 96 = b := by
  constructor
  · exact (Vector.extract_append_left (xs := a) (ys := b)).trans (by simp; exact Vector.cast_rfl)
  · exact (Vector.extract_append_right (xs := a) (ys := b) (i := 48)).trans (by simp; exact Vector.cast_rfl)

private theorem read_halves (m : Memory) (p : BitVec 64) :
    readMemoryBytes m p = (readWords m p).bytes.append (readWords m (p + 48#64)).bytes :=
  Crypto.BlsG2Compress.output_halves m p

theorem high_read (m : Memory) (p : BitVec 64) :
    (readWords m p).bytes = (readMemoryBytes m p).extract 0 48 := by
  rw [read_halves]
  exact (halves _ _).1.symm

theorem low_read (m : Memory) (p : BitVec 64) :
    (readWords m (p + 48#64)).bytes = (readMemoryBytes m p).extract 48 96 := by
  rw [read_halves]
  exact (halves _ _).2.symm

theorem masked_bytes (m : Memory) (p : BitVec 64) :
    readMemoryBytes (m.write8 p (m.read8 p &&& 0x1f)) p = masked (readMemoryBytes m p) := by
  unfold masked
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
    rw [Vector.getElem_set_ne (by decide : 0 < 96) fit (by omega : 0 ≠ i)]
    simp [readMemoryBytes, read8_write8, off]

theorem masked_input (m : Memory) (destination source : BitVec 64) :
    readMemoryBytes ((copyWords m destination source 12).write8 destination
      ((copyWords m destination source 12).read8 destination &&& 0x1f)) destination =
      masked (readMemoryBytes m source) := by
  rw [masked_bytes, copied_input]

theorem parser_inputs {m : Memory} {p : BitVec 64} {bytes : Input}
    (ready : readMemoryBytes m p = masked bytes) :
    (readWords m p).bytes = highBytes bytes ∧ (readWords m (p + 48#64)).bytes = lowBytes bytes := by
  rw [high_read, low_read, ready]
  exact ⟨rfl, rfl⟩

#print axioms copied_input
#print axioms high_read
#print axioms low_read
#print axioms masked_bytes
#print axioms masked_input
#print axioms parser_inputs

end Crypto.BlsG2Uncompress.ARM64
