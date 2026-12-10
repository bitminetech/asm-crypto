import Proofs.BlsG1InSubgroup.RISCVScalarArguments
import Proofs.BlsG1Mul.RISCVStandardAmbientResult

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG1Mul.Standard.RISCV64
  (Image imagesAt scopeAt codeBytes SailRun scheduled_transfer_preserves_system)

theorem retire_scalar {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {entry t expected : CPU} {machine : Machine} {events : List (List Access)}
    (path : Replay (imagesAt entry) entry events expected)
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt entry) (memoryEvent a))
    (held : ∀ p, (scopeAt entry).protected p → scope.protected p)
    (exclusive : ∀ p, (scopeAt entry).exclusive p → scope.exclusive p)
    (agreement : BorrowAgreement scope.protected entry t)
    (code : Loaded (imagesAt entry) t.mem)
    (placed : ∀ r : Image, ChunkCodePlacement ((imagesAt entry).bytes r) ((imagesAt entry).address r) t.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine t) :
    ∃ final out, SailRun env tick machine t events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected expected out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have accesses e (inTrace : e ∈ events) a (inEvent : a ∈ e) : CallAccess scope (memoryEvent a) := by
    obtain ⟨reads, writes, tail⟩ := allowed e inTrace a inEvent
    exact ⟨fun p hp => held p (reads p hp), fun p hp => exclusive p (writes p hp), tail⟩
  have fetch (p) (h : codeBytes entry p) : scope.protected p := held p (.inl (.inl h))
  obtain ⟨out, run, agree⟩ := path.scheduled env tick agreement
    (fun e he a ha => within_scope (accesses e he a ha))
    (fun r j hj => fetch _ ⟨r,j,by omega,rfl⟩)
  obtain ⟨final, retired, view, stable⟩ :=
    scheduled_transfer_preserves_system entry run code placed fetch ram accesses board state
  exact ⟨final,out,retired,view,stable,agree,accesses⟩

#print axioms retire_scalar

end Crypto.BlsG1InSubgroup.RISCV64
