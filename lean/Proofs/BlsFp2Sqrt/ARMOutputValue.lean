import Proofs.BlsFp2Sqrt.ARMOutputLoop
import Proofs.BlsFp6Neg.NestedMemory

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Add.ARM64 (word_store_same)

private def outputOffset (b : Bool) (i : Fin 6) := 8 * i.val + if b then 48 else 0

theorem output_apart {s : State} (rights : OutputRights s) (b d : Bool) (i j : Fin 6)
    (distinct : b ≠ d ∨ i ≠ j) :
    (wordArea (outputWordAddress s b i.val)).Disjoint (wordArea (outputWordAddress s d j.val)) := by
  have unequal : outputOffset b i ≠ outputOffset d j := by
    intro eq
    have hi := i.isLt
    have hj := j.isLt
    cases b <;> cases d <;> simp [outputOffset] at eq distinct <;>
      first | omega | exact distinct (Fin.eq_of_val_eq (by omega))
  have fits (x : Bool) (k : Fin 6) : outputOffset x k + 8 ≤ (destinationArea s).bytes := by
    have hi := k.isLt
    change outputOffset x k + 8 ≤ 96
    cases x <;> simp [outputOffset] <;> omega
  have mul (x : Bool) (k : Fin 6) : outputOffset x k % 8 = 0 := by
    cases x <;> simp [outputOffset] <;> omega
  by_cases order : outputOffset b i < outputOffset d j
  · exact regionSlices_disjoint (destinationArea s) (outputOffset b i) 8 (outputOffset d j) 8
      rights.target (by have := mul b i; have := mul d j; omega) (fits d j)
  · intro p pair
    exact regionSlices_disjoint (destinationArea s) (outputOffset d j) 8 (outputOffset b i) 8
      rights.target (by have := mul b i; have := mul d j; omega) (fits b i) p pair.symm

private theorem write_preserves {s : State} (rights : OutputRights s) (m : Arm64.Memory)
    (b d : Bool) (i j : Fin 6) (distinct : b ≠ d ∨ i ≠ j) (value : Address) :
    (m.write64 (outputWordAddress s b i.val) value).read64 (outputWordAddress s d j.val) =
      m.read64 (outputWordAddress s d j.val) := by
  apply read64_eq_of_cells
  intro k
  let p := outputWordAddress s d j.val + BitVec.ofNat 64 k.val
  have hit : (wordArea (outputWordAddress s d j.val)).Contains p :=
    caller_region_contains_offset _ (dest_valid rights d j) k.val k.isLt
  have away : 8 ≤ (p - outputWordAddress s b i.val).toNat :=
    caller_outside_delta _ (dest_valid rights b i) p
      (fun h => output_apart rights b d i j distinct p ⟨h, hit⟩)
  exact write64_cells_outside _ _ _ _ away

theorem written_word {s : State} (rights : OutputRights s) (n : Nat) (bound : n ≤ 6) (b : Bool)
    (i : Fin 6) (writtenIndex : i.val < n) :
    (written s n).read64 (outputWordAddress s b i.val) = s.mem.read64 (sourceWordAddress s b i.val) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let j : Fin 6 := ⟨n, by omega⟩
    by_cases last : i.val = n
    · have equal : i = j := Fin.eq_of_val_eq last
      rw [equal]
      cases b with
      | false =>
        rw [written, write_preserves rights _ true false j j (.inl (by decide))]
        exact word_store_same _ _ _
      | true => exact word_store_same _ _ _
    · have different : j ≠ i := fun h => last ((congrArg Fin.val h).symm)
      rw [written, write_preserves rights _ true b j i (.inr different),
        write_preserves rights _ false b j i (.inr different)]
      exact ih (by omega) (by omega)

def selectedValue (s : State) (b : Bool) : Words :=
  readWords s.mem ((sourceArea s).base + if s.pstate.z == b then 0#64 else 48#64)

theorem written_coefficients {s : State} (rights : OutputRights s) :
    readFp2 (written s 6) (destinationArea s).base = ⟨selectedValue s false, selectedValue s true⟩ := by
  have words (b : Bool) (i : Fin 6) :
      (written s 6).read64 (((destinationArea s).base + (if b then 48#64 else 0#64)) + BitVec.ofNat 64 (8*i.val)) =
        nthWord (selectedValue s b) i.val := by
    have d : ((destinationArea s).base + (if b then 48#64 else 0#64)) + BitVec.ofNat 64 (8*i.val) =
        outputWordAddress s b i.val := by cases b <;> simp [outputWordAddress, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 48#64]
    rw [d, written_word rights 6 (by decide) b i i.isLt]
    unfold selectedValue sourceWordAddress
    cases flag : (s.pstate.z == b) <;>
      fin_cases i <;> simp [readWords, nthWord, BitVec.ofNat_add, BitVec.add_assoc, flag]
  have full (b : Bool) :
      readWords (written s 6) ((destinationArea s).base + (if b then 48#64 else 0#64)) = selectedValue s b := by
    have w := congrArg id (words b 0)
    simp only [show BitVec.ofNat 64 (8 * (0 : Fin 6).val) = 0#64 by rfl, BitVec.add_zero] at w
    cases val : selectedValue s b
    simp only [val, nthWord] at w
    simp only [readWords, Words.mk.injEq]
    exact ⟨w, by simpa only [val, nthWord] using words b 1,
      by simpa only [val, nthWord] using words b 2,
      by simpa only [val, nthWord] using words b 3,
      by simpa only [val, nthWord] using words b 4,
      by simpa only [val, nthWord] using words b 5⟩
  unfold readFp2
  have a := full false
  have b := full true
  simp only [if_false, Bool.false_eq_true, BitVec.add_zero, if_true] at a b
  rw [a, b]

end Crypto.BlsFp2Sqrt.ARM64
