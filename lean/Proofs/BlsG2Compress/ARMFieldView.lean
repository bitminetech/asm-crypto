import Proofs.BlsFp12Mul.ARMViewReplay

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (Program)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read restricted_write restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem rxCell {m : Arm64.Memory} {sc : BorrowScope} {p : Address}
    (held : sc.protected p) (perm : m.perm p = some Arm64.Perm.rx) :
    (restrictMem sc m).cells p = m.cells p := by
  classical
  cases has : m.cells p with
  | none => simp [restrictMem, has]
  | some cell =>
    obtain ⟨bits, value⟩ := cell
    cases bits with
    | none => simp [restrictMem, restrictPerm, has, held]
    | some bits =>
      have eq : bits.rwx = Arm64.Perm.rx := by simpa [Arm64.Memory.perm, has] using perm
      have w : bits.w = false := congrArg Arm64.Perm.w eq
      cases bits
      simp_all [restrictMem, restrictPerm]

theorem field_code_view {m : Arm64.Memory} {sc : BorrowScope} {image : Program}
    (loaded : image.CodeLoaded m)
    (included : ∀ i < image.code.length, sc.protected (image.base + BitVec.ofNat 64 i)) :
    image.CodeLoaded (restrictMem sc m) := by
  apply codeLoaded_of_cells loaded
  intro i hi
  obtain ⟨_, perm, _⟩ := (codeLoaded_iff.mp loaded).2.2 i hi
  exact rxCell (included i hi) perm

theorem field_read_view {m : Arm64.Memory} {sc : BorrowScope} {p : Address}
    (included : sc.protected p) (grant : m.canRead p 1 = true) :
    (restrictMem sc m).canRead p 1 = true := by
  rw [restricted_read]
  · exact grant
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using included

theorem field_write_view {m : Arm64.Memory} {sc : BorrowScope} {p : Address}
    (included : sc.exclusive p) (grant : m.canWrite p 1 = true) :
    (restrictMem sc m).canWrite p 1 = true := by
  rw [restricted_write]
  · exact grant
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using included

theorem field_words_view (m : Arm64.Memory) (sc : BorrowScope) (p : Address) :
    readWords (restrictMem sc m) p = readWords m p := by
  simp only [readWords, restricted_read64]

end Crypto.BlsG2Compress.ARM64
