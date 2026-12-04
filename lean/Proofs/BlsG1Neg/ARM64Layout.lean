import Reference.BlsG1Neg
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)

def wholePoint (base : Address) : Region := ⟨base, 144⟩
def coordinate (base : Address) (i : Fin 3) : Address := base + BitVec.ofNat 64 (48 * i.val)
def coordinateRegion (base : Address) (i : Fin 3) : Region := ⟨coordinate base i, 48⟩

theorem coordinate_valid {base : Address} (valid : (wholePoint base).Valid) (i : Fin 3) :
    (coordinateRegion base i).Valid := by
  have inside := i.isLt
  change base.toNat + 144 ≤ 2 ^ 64 at valid
  change (base + BitVec.ofNat 64 (48 * i.val)).toNat + 48 ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 48 * i.val < 2 ^ 64)]
  omega

theorem coordinate_inside {base p : Address} (valid : (wholePoint base).Valid) (i : Fin 3)
    (h : (coordinateRegion base i).Contains p) : (wholePoint base).Contains p := by
  have inside := i.isLt
  change base.toNat + 144 ≤ 2 ^ 64 at valid
  change (base + BitVec.ofNat 64 (48 * i.val)).toNat ≤ p.toNat ∧
    p.toNat < (base + BitVec.ofNat 64 (48 * i.val)).toNat + 48 at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 48 * i.val < 2 ^ 64)] at h
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 144
  omega

theorem coordinates_disjoint {base : Address} (valid : (wholePoint base).Valid) {i j : Fin 3}
    (different : i ≠ j) : (coordinateRegion base i).Disjoint (coordinateRegion base j) := by
  have iBound := i.isLt
  have jBound := j.isLt
  have unequal : i.val ≠ j.val := fun h => different (Fin.ext h)
  change base.toNat + 144 ≤ 2 ^ 64 at valid
  intro p both
  change ((base + BitVec.ofNat 64 (48 * i.val)).toNat ≤ p.toNat ∧
    p.toNat < (base + BitVec.ofNat 64 (48 * i.val)).toNat + 48) ∧
    ((base + BitVec.ofNat 64 (48 * j.val)).toNat ≤ p.toNat ∧
    p.toNat < (base + BitVec.ofNat 64 (48 * j.val)).toNat + 48) at both
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 48 * j.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 48 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 48 * j.val < 2 ^ 64)] at both
  omega

def pointAt (m : Arm64.Memory) (base : Address) : Point :=
  ⟨(readWords m (coordinate base 0)).bytes,
    (readWords m (coordinate base 1)).bytes,
    (readWords m (coordinate base 2)).bytes⟩

private theorem words_congr {m n : Arm64.Memory} {a : Address}
    (same : ∀ i : Fin 6, m.read64 (a + BitVec.ofNat 64 (8 * i.val)) =
      n.read64 (a + BitVec.ofNat 64 (8 * i.val))) : readWords m a = readWords n a := by
  have h0 := same 0
  have h1 := same 1
  have h2 := same 2
  have h3 := same 3
  have h4 := same 4
  have h5 := same 5
  change m.read64 (a + 0#64) = n.read64 (a + 0#64) at h0
  rw [BitVec.add_zero] at h0
  unfold readWords
  rw [h0, show m.read64 (a + 8) = n.read64 (a + 8) from h1,
    show m.read64 (a + 16) = n.read64 (a + 16) from h2,
    show m.read64 (a + 24) = n.read64 (a + 24) from h3,
    show m.read64 (a + 32) = n.read64 (a + 32) from h4,
    show m.read64 (a + 40) = n.read64 (a + 40) from h5]

theorem words_from_cells {a : Address} {m n : Arm64.Memory}
    (valid : (⟨a, 48⟩ : Region).Valid)
    (agreement : ∀ p, (⟨a, 48⟩ : Region).Contains p → m.cells p = n.cells p) :
    readWords m a = readWords n a := by
  apply words_congr
  intro i
  apply read64_eq_of_cells
  intro j
  apply agreement
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have hi := i.isLt; have hj := j.isLt; change 8 * i.val + j.val < 48; omega)

theorem copied_words (m : Arm64.Memory) (src dst : Address) :
    readWords (writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 6) dst = readWords m src := by
  have copied (i : Fin 6) :=
    writeWords_word m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6 i.val i.isLt (by decide)
  unfold readWords
  have h0 := copied 0
  change (writeWords m dst _ 6).read64 (dst + 0#64) = m.read64 (src + 0#64) at h0
  rw [BitVec.add_zero, BitVec.add_zero] at h0
  have h1 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 8) = m.read64 (src + 8) := copied 1
  have h2 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 16) = m.read64 (src + 16) := copied 2
  have h3 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 24) = m.read64 (src + 24) := copied 3
  have h4 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 32) = m.read64 (src + 32) := copied 4
  have h5 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 40) = m.read64 (src + 40) := copied 5
  rw [h0, h1, h2, h3, h4, h5]

end Crypto.BlsG1Neg.ARM64
