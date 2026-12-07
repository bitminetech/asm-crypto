import Proofs.BlsPsi2.Layout
import Proofs.BlsG1Double.SelectMemory

namespace Crypto.BlsPsi2

open Crypto.Baseline
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp6Neg (readFp2 fp2Region fp2_bytes_agree)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

abbrev Addr := BitVec 64

theorem read_words_at (m : Arm64.Memory) (p : Addr) (i : Fin 6) :
    m.read64 (p+BitVec.ofNat 64 (8 * i.val)) = nthWord (readWords m p) i.val := by
  fin_cases i <;> simp [readWords,nthWord,BitVec.add_zero]

theorem write_read_words (m : Arm64.Memory) (p : Addr) (f : Nat → Addr) (w : Words)
    (same : ∀ i : Fin 6, f i.val = nthWord w i.val) :
    readWords (writeWords m p f 6) p = w := by
  apply words_from_read
  intro i
  exact (writeWords_word _ _ _ _ _ i.isLt (by decide)).trans (same i)

theorem read_selected (m : Arm64.Memory) (dst src : Addr) :
    readFp2 (writeWords m dst (fun i => m.read64 (src+BitVec.ofNat 64 (8 * i))) 12) dst = readFp2 m src := by
  let values : Nat → Addr := fun i => m.read64 (src+BitVec.ofNat 64 (8 * i))
  have low : readWords (writeWords m dst values 12) dst = readWords m src := by
    apply words_from_read
    intro i
    exact (writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)).trans (read_words_at m src i)
  have high : readWords (writeWords m dst values 12) (dst+48#64) = readWords m (src+48#64) := by
    apply words_from_read
    intro i
    have spacing (p : Addr) : p+48#64+BitVec.ofNat 64 (8 * i.val) =
        p+BitVec.ofNat 64 (8 * (6+i.val)) := by
      rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
    rw [spacing dst,writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)]
    change m.read64 (src+BitVec.ofNat 64 (8 * (6+i.val))) = _
    rw [← spacing src]
    exact read_words_at m (src+48#64) i
  exact congrArg₂ Coefficients.mk low high

theorem outside_written_coordinate (m : Arm64.Memory) (dst addr : Addr) (words : Nat → Addr)
    (written : Nat) (dstValid : (⟨dst,8*written⟩ : Region).Valid)
    (coordValid : (fp2Region addr).Valid)
    (apart : (⟨dst,8*written⟩ : Region).Disjoint (fp2Region addr)) :
    readFp2 (writeWords m dst words written) addr = readFp2 m addr := by
  apply fp2_bytes_agree _ _ coordValid
  intro p belongs
  have distance := caller_outside_delta _ dstValid p (fun h => apart p ⟨h,belongs⟩)
  exact writeWords_outside _ _ _ _ _ distance

theorem select_observed_value (m : Arm64.Memory) (dst src : Addr) (finite : Bool) :
    readCoordinate (writeWords m dst (fun i => m.read64 ((if finite then src else dst)+BitVec.ofNat 64 (8 * i))) 12) dst =
      if finite then readCoordinate m src else readCoordinate m dst := by
  cases finite
  · exact congrArg Coefficients.values (read_selected m dst dst)
  · exact congrArg Coefficients.values (read_selected m dst src)

end Crypto.BlsPsi2
