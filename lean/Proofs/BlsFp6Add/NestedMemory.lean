import Proofs.BlsFp6Add.Limbs
import Proofs.BlsFp6Add.NestedRegions

namespace Crypto.BlsFp6Add

open Crypto.Baseline (Region)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def fp2Region (base : Word) : Region := ⟨base, 96⟩

def readFp2 (m : Arm64.Memory) (base : Word) : Crypto.BlsFp2Add.Coefficients :=
  ⟨readWords m base, readWords m (base + 48#64)⟩

def gatherFp6 (fromMemory : Fin 3 → Crypto.BlsFp2Add.Coefficients) : Coefficients :=
  ⟨fromMemory 0, fromMemory 1, fromMemory 2⟩

def readFp6 (m : Arm64.Memory) (base : Word) : Coefficients :=
  gatherFp6 (fun i => readFp2 m (coefficientRegion base i).base)

theorem fp2_boundary {base : Word} (fit : (fullRegion base).Valid) (i : Fin 3) :
    (fp2Region (coefficientRegion base i).base).Valid := coefficient_valid _ fit _

theorem fp2_bytes_agree (m n : Arm64.Memory) {base : Word} (valid : (fp2Region base).Valid)
    (same : ∀ p, (fp2Region base).Contains p → m.cells p = n.cells p) :
    readFp2 m base = readFp2 n base := by
  have lane (offset : Nat) (bound : offset + 48 ≤ 96) :
      readWords m (base + BitVec.ofNat 64 offset) = readWords n (base + BitVec.ofNat 64 offset) := by
    apply words_from_read
    intro i
    have read :
        m.read64 (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) =
          n.read64 (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      apply same
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ valid
      change offset + (8 * i.val + j.val) < 96
      have := i.isLt
      have := j.isLt
      omega
    rw [read]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  have low := lane 0 (by decide)
  have high := lane 48 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  exact congrArg₂ Crypto.BlsFp2Add.Coefficients.mk low high

end Crypto.BlsFp6Add
