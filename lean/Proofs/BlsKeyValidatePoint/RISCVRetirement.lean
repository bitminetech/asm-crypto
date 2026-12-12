import Proofs.BlsKeyValidatePoint.RISCVWrapper
import Proofs.BlsG1InSubgroup.RISCVWrapperRetirement

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Replay checkFragment fragment_replay)

theorem retire_wrapper_replay {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat}
    {s t expected : CPU} {events : List (List Access)} {machine : Machine}
    (replay : Replay riscvInstructions base s events expected)
    (agreement : BorrowAgreement scope.protected s t)
    (permissions : ScopedPermissions scope s.mem)
    (placed : ScheduledCode env riscvInstructions base t)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine t) :
    ∃ final out, SailRun env tick machine t events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected expected out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have accesses := replay.borrowed_accesses permissions
  obtain ⟨out, run, same⟩ := replay.scheduled env tick agreement
    (fun e he a ha => within_scope (accesses e he a ha)) placed.held
  obtain ⟨final, path, view, stable⟩ := run.to_sail wrapper_sail_image placed ram accesses board state
  exact ⟨final, out, path, view, stable, same, accesses⟩

theorem retire_fragment {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {off tick : Nat} {ops : List Op}
    {s t : CPU} {machine : Machine}
    (checked : checkFragment riscvInstructions off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : Crypto.P256.ModAdd.RISCV64.Linked.Loaded riscvInstructions base s.mem)
    (entry : CodeGrants riscvInstructions base s) (data : DataGrants ops s)
    (agreement : BorrowAgreement scope.protected s t)
    (permissions : ScopedPermissions scope s.mem)
    (placed : ScheduledCode env riscvInstructions base t)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine t) :
    ∃ final out, SailRun env tick machine t (observations ops s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded ops s) out ∧
      ∀ e ∈ observations ops s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have replay := fragment_replay checked pc image entry data
  exact retire_wrapper_replay replay agreement permissions placed ram board state


theorem fragments :
    checkFragment riscvInstructions 0 capture = true ∧
    checkFragment riscvInstructions 34 [parserCall] = true ∧
    checkFragment riscvInstructions 38 [parserGuard] = true ∧
    checkFragment riscvInstructions 68 subgroupArgs = true ∧
    checkFragment riscvInstructions 72 [subgroupCall] = true ∧
    checkFragment riscvInstructions 76 [subgroupFlag, subgroupGuard] = true ∧
    checkFragment riscvInstructions 106 (finish true) = true ∧
    checkFragment riscvInstructions 138 (finish false) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms retire_wrapper_replay
#print axioms retire_fragment
#print axioms fragments

end Crypto.BlsKeyValidatePoint.RISCV64
