import Proofs.KzgComputeChallenge.RISCVHashOuter
open private scalar_view scalar_frame from Proofs.BlsFp6Mul.RISCVViewReplay
open private permitted_lift from Proofs.KzgChallenge.RISCVView

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 view_mem restricted_exec)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow within_scope)
open Crypto.Kzg.ComputeChallenge (Delegated)

theorem restore_sha {sc : BorrowScope} {base : Addr} {small output : CPU} {ops : List Instruction}
    (path : ImageExecution base small ops output) (grants : PermittedPath base small ops)
    (actual : CPU) (seen : small = view sc actual) :
    ∃ out, ImageExecution base actual ops out ∧ PermittedPath base actual ops ∧
      output = view sc out ∧ (∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p) ∧
      accessTrace ops small = accessTrace ops actual ∧
      ∀ a ∈ accessTrace ops actual, CallAccess sc (memoryEvent a) := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.nil _,.nil _,seen,fun _ _ => rfl,rfl,by simp [accessTrace]⟩
  | @cons s out i tail decoded last rest ih =>
    subst s
    cases grants with
    | cons image allowed later =>
      have obs := BorrowAgreement.observations (P := fun _ => False) (s := view sc actual)
        (t := actual) ⟨rfl,rfl,fun _ h => h.elim⟩ i
      rw [obs,view_mem] at allowed
      have access := List.all_eq_true.mp allowed
      have owned := fun a hit => permitted_access_borrow (restricted_scope sc actual.mem) a (access a hit)
      obtain ⟨endCPU,serial,perms,placed,off,trace,owns⟩ := ih later (i.step actual) (scalar_view sc i actual)
      have loaded : ImageLoaded base actual.mem := by
        intro j hj
        exact (restricted_read8 sc actual.mem _).symm.trans (image j hj)
      have permit := List.all_eq_true.mpr (fun a hit => permitted_lift sc actual.mem a (access a hit))
      refine ⟨endCPU,.cons decoded last serial,.cons loaded permit perms,placed,
        fun p h => (off p h).trans (scalar_frame sc actual i owned p h),?_,?_⟩
      · rw [accessTrace,accessTrace,obs,trace]
      · intro a hit
        rw [accessTrace] at hit
        exact (List.mem_append.mp hit).elim (owned a) (owns a)

#print axioms restore_sha
end Crypto.Kzg.Challenge.RISCV64
