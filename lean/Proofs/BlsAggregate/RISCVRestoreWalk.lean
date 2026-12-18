import Proofs.BlsG2Uncompress.RISCVInvocation
import Proofs.BlsAggregate.RISCVParse

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsG2Uncompress.RISCV64 (lift_inverse)
open scoped Classical

private theorem scoped_read (scope : BorrowScope) (m : Memory) (p : Addr) :
    ((restrictMem scope m).perm p).r = ((m.perm p).r && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_exec (scope : BorrowScope) (m : Memory) (p : Addr) :
    ((restrictMem scope m).perm p).x = ((m.perm p).x && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_write (scope : BorrowScope) (m : Memory) (p : Addr) :
    (((restrictMem scope m).perm p).w && !((restrictMem scope m).perm p).x) =
      (((m.perm p).w && !(m.perm p).x) && decide (scope.exclusive p)) := by
  by_cases holds : scope.protected p
  · cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;>
        simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx,
          Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · have outside : ¬scope.exclusive p := fun hit => holds (.inr hit)
    cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, outside, Arm64.Perm.rwx]


theorem narrow_permissions {sc : BorrowScope} {m : Memory} (scope : BorrowScope)
    (r : ScopedPermissions sc m) : ScopedPermissions sc (restrictMem scope m) := by
  refine ⟨?_,?_,?_⟩ <;> intro p h
  · rw [scoped_read] at h
    exact r.read p ((Bool.and_eq_true _ _).mp h).1
  · rw [scoped_exec] at h
    exact r.exec p ((Bool.and_eq_true _ _).mp h).1
  · rw [scoped_write] at h
    exact r.write p ((Bool.and_eq_true _ _).mp h).1

theorem restore_walk {s t full : CPU} {e : List (List Access)} {sc : BorrowScope}
    (run : Walk s e t) (small : s = view sc full) :
    ∃ raw, Walk full e raw ∧ t = view sc raw ∧
      ∀ p, ¬sc.exclusive p → raw.mem.cells p = full.mem.cells p := by
  induction run generalizing full with
  | nil => exact ⟨full,.nil _,small,fun _ _ => rfl⟩
  | scalar image verified path =>
    obtain ⟨raw,replay,seen,frame⟩ := restore_replay path full small
    rw [small] at image
    exact ⟨raw,.scalar image.widen verified replay,seen,frame⟩
  | poly image verified path =>
    obtain ⟨raw,replay,seen,frame⟩ := restore_poly path full small
    rw [small] at image
    exact ⟨raw,.poly image.widen verified replay,seen,frame⟩
  | power code path =>
    obtain ⟨raw,replay,seen,frame⟩ := restore_power path full small
    rw [small] at code
    exact ⟨raw,.power (fun h => code (narrow_permissions sc h)) replay,seen,frame⟩
  | inverse path =>
    cases path with
    | run c p =>
      obtain ⟨raw,actual,seen,frame⟩ := lift_inverse p small
      exact ⟨raw,.inverse actual,seen,frame⟩
  | append _ _ first last =>
    obtain ⟨mid,p,midView,f⟩ := first small
    obtain ⟨raw,q,seen,g⟩ := last midView
    exact ⟨raw,.append p q,seen,fun x h => (g x h).trans (f x h)⟩

#print axioms narrow_permissions
#print axioms restore_walk

end Crypto.BlsAggregate.RISCV64
