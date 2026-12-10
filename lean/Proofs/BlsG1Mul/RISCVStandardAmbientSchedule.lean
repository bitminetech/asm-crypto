import Proofs.BlsG1Mul.RISCVStandardAmbientPair
import Proofs.BlsG1Mul.RISCVStandardSailTransfer

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem ambient_schedule (entry out : CPU) {events : List (List Access)}
    (path : Crypto.RISCV64.Linked.Replay (imagesAt entry) entry events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt entry) (memoryEvent a))
    (env : MemorySchedule (scopeAt entry).protected) :
    ∃ final, Crypto.RISCV64.Linked.Scheduled (imagesAt entry) env 0 entry events final ∧
      BorrowAgreement (scopeAt entry).protected out final := by
  apply path.scheduled env 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (rights e he a ha))
  intro r i hi
  exact Or.inl (Or.inl ⟨r,i,by omega,rfl⟩)

theorem ambient_sail_schedule (entry out : CPU) {events : List (List Access)}
    (path : Crypto.RISCV64.Linked.Replay (imagesAt entry) entry events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt entry) (memoryEvent a))
    (code : Crypto.RISCV64.Linked.Loaded (imagesAt entry) entry.mem)
    (place : ∀ r : Image, ChunkCodePlacement ((imagesAt entry).bytes r) ((imagesAt entry).address r) entry.mem)
    (data : ∀ p, (scopeAt entry).protected p → RAMWindow p 1)
    (env : MemorySchedule (scopeAt entry).protected) {m : Machine}
    (board : ScalarBoard m) (view : StateAgrees m entry) :
    ∃ final actual, Crypto.RISCV64.Linked.Scheduled (imagesAt entry) env 0 entry events final ∧
      BorrowAgreement (scopeAt entry).protected out final ∧
      SailRun env 0 m entry events actual final ∧ StateAgrees actual final ∧ SystemRegistersAgree m actual := by
  obtain ⟨final, scheduled, same⟩ := ambient_schedule entry out path rights env
  obtain ⟨actual, run, agree, system⟩ := scheduled_transfer_preserves_system entry scheduled code place
    (fun _ h => Or.inl (Or.inl h)) data rights board view
  exact ⟨final,actual,scheduled,same,run,agree,system⟩

#print axioms ambient_schedule
#print axioms ambient_sail_schedule
end Crypto.BlsG1Mul.Standard.RISCV64
