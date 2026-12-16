import Proofs.KzgQuotientInDomain.Child
import Proofs.BlsFp6Mul.RISCVMemoryView

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.Kzg.BatchInverse (Stack words residue)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read restricted_write
  restricted_exec restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

/-- This internal memory projection only narrows writes. The enclosing call
    has already restricted fetches and reads to the caller's borrowed regions. -/
def window (f : Stack) (r : BatchInverse.Request) : BorrowScope where
  shared p := ¬ (f.area.Contains p ∨ r.dest.Contains p)
  exclusive p := f.area.Contains p ∨ r.dest.Contains p

variable {f : Stack} {r : BatchInverse.Request} {p : Address} {n : Nat} {m : Arm64.Memory}

theorem held (f : Stack) (r : BatchInverse.Request) (p : Address) : (window f r).protected p :=
  (Classical.em _).symm

theorem window_read : (restrictMem (window f r) m).canRead p n = m.canRead p n :=
  restricted_read (fun _ _ => held _ _ _)

theorem window_exec : (restrictMem (window f r) m).canExec p n = m.canExec p n :=
  restricted_exec (fun _ _ => held _ _ _)

theorem window_write (inside : f.area.Contains p ∨ r.dest.Contains p) :
    (restrictMem (window f r) m).canWrite p 1 = m.canWrite p 1 := by
  apply restricted_write
  intro i hi
  rw [show i = 0 by omega,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  exact inside

theorem window_limbs (f : Stack) (r : BatchInverse.Request) (m : Arm64.Memory) (p : Address) :
    readLimbs (restrictMem (window f r) m) p = readLimbs m p := by
  simp only [readLimbs,restricted_read64]

theorem window_words (f : Stack) (r : BatchInverse.Request) (a : Region) (m : Arm64.Memory) (i len : Nat) :
    words a (restrictMem (window f r) m) i len = words a m i len := by
  induction len generalizing i with
  | zero => rfl
  | succ n ih => rw [words,words,residue,window_limbs,ih]; rfl

theorem window_readonly (h : ((m.perm p).w && !(m.perm p).x) = false) :
    (((restrictMem (window f r) m).perm p).w && !((restrictMem (window f r) m).perm p).x) = false := by
  classical
  cases e : m.cells p with
  | none => simp [restrictMem,Arm64.Memory.perm,e,Arm64.Perm.rwx]
  | some c =>
    rcases c with ⟨perm,value⟩
    cases perm <;> simp [restrictMem,restrictPerm,Arm64.Memory.perm,e,held,Arm64.Perm.rwx] at h ⊢
    all_goals simp_all

end Crypto.Kzg.QuotientInDomain
