import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsFp12Mul.ARMDispatch
import Proofs.BlsFp6Mul.RISCVMulChild

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read
  restricted_write view_read_coefficients)

theorem restrict_byte_read {sc : BorrowScope} {m : Arm64.Memory} {p : Word}
    (held : sc.protected p) (granted : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  have inRange : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have atZero : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read inRange).trans granted

theorem restrict_byte_write {sc : BorrowScope} {m : Arm64.Memory} {p : Word}
    (held : sc.exclusive p) (granted : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  have inRange : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have atZero : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write inRange).trans granted

theorem readFp6_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    readFp6 (restrictMem sc m) p = readFp6 m p := by
  unfold readFp6
  apply congrArg BlsFp6Neg.gatherFp6
  funext i
  exact view_read_coefficients _ _ _

theorem readWords_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) (n : Nat) :
    BlsFp2Mul.ARM64.readWords (restrictMem sc m) p n = BlsFp2Mul.ARM64.readWords m p n := by
  simp only [BlsFp2Mul.ARM64.readWords, restricted_read64]

set_option maxRecDepth 18000 in
theorem code_view {sc : BorrowScope} {program : Arm64.Program} {m : Arm64.Memory}
    (actual : program.CodeLoaded m)
    (held : ∀ i < program.code.length, sc.protected (program.base + BitVec.ofNat 64 i)) :
    program.CodeLoaded (restrictMem sc m) := by
  obtain ⟨aligned, endFits, contents⟩ := codeLoaded_iff.mp actual
  apply codeLoaded_iff.mpr
  refine ⟨aligned, endFits, ?_⟩
  intro i hi
  let p := program.base + BitVec.ofNat 64 i
  obtain ⟨value, flags, reclaimed⟩ := contents i hi
  change m.perm p = _ at flags
  change m.isLazyFree p = _ at reclaimed
  refine ⟨(restricted_read8 sc m p).trans value, ?_⟩
  change (restrictMem sc m).perm p = some Arm64.Perm.rx ∧ (restrictMem sc m).isLazyFree p = false
  have owned : sc.protected p := held i hi
  cases record : m.cells p with
  | none => simp [Arm64.Memory.perm, record] at flags
  | some entry =>
    obtain ⟨perm, byte⟩ := entry
    cases perm with
    | none => simp [Arm64.Memory.perm, record] at flags
    | some bit =>
      have rwx : bit.rwx = Arm64.Perm.rx := by
        simpa only [Arm64.Memory.perm, record, Option.some.injEq] using flags
      have lazy : bit.lazyFree = false := by simpa [Arm64.Memory.isLazyFree, record] using reclaimed
      cases bit
      simp [Arm64.Perm.rwx, Arm64.Perm.rx] at rwx
      simp [restrictMem, restrictPerm, Arm64.Memory.perm, Arm64.Memory.isLazyFree, record, owned, Arm64.Perm.rwx,
        Arm64.Perm.rx, rwx]
      exact lazy

end Crypto.BlsFp12Mul.ARM64
