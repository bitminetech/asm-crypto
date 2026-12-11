import Proofs.BlsG1InSubgroup.RISCVWrapperRetirement
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_scope restore_replay)

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

/-- The local view denies writes to borrowed shared bytes and ignores unrelated
    executable and readable memory. Sail still executes on the live full memory. -/
theorem retire_wrapper_from_view {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat}
    {s actual expected : CPU} {events : List (List Access)} {machine : Machine}
    (replay : Replay riscvInstructions base (view scope s) events expected)
    (agreement : BorrowAgreement scope.protected s actual)
    (placed : ScheduledCode env riscvInstructions base actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ shadow final out, SailRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected shadow out ∧ expected = view scope shadow ∧
      (∀ p, scope.protected p → ¬scope.exclusive p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (view scope s).mem := by
    rw [view_mem]
    exact restricted_scope _ _
  have accesses := replay.borrowed_accesses permissions
  obtain ⟨shadow,path,seen,frame⟩ := restore_replay replay s rfl
  obtain ⟨out,run,same⟩ := path.scheduled env tick agreement
    (fun e he a ha => within_scope (accesses e he a ha)) placed.held
  obtain ⟨final,retired,retiredView,system⟩ := run.to_sail wrapper_sail_image placed ram accesses board state
  exact ⟨shadow,final,out,retired,retiredView,system,same,seen,
    fun p held away => (same.memory p held).symm.trans (frame p away), accesses⟩

#print axioms retire_wrapper_from_view

end Crypto.BlsG1InSubgroup.RISCV64
