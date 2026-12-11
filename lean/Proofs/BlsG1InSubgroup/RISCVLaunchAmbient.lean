import Proofs.BlsG1InSubgroup.RISCVChildLaunch
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun checkFragment fragment_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_exec restricted_scope)
open Crypto.Keccak256 (byteLength)

set_option maxHeartbeats 6000000

private theorem retire_launch {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick off : Nat}
    {s actual : CPU} {machine : Machine} {ops : List Op}
    (checked : checkFragment riscvInstructions off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (agreement : BorrowAgreement scope.protected s actual)
    (grants : ∀ cpu, DataGrants ops cpu)
    (trace : ∀ {u v : CPU}, u.pc = v.pc → observations ops u = observations ops v)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations ops s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded ops s) out ∧
      ∀ e ∈ observations ops s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have replay := fragment_replay checked pc entry.image
    (wrapper_grants align entry) (grants s)
  let localCPU := view scope s
  have image : Crypto.P256.ModAdd.RISCV64.Linked.Loaded riscvInstructions base localCPU.mem := by
    intro j hj
    change UInt8.ofBitVec ((view scope s).mem.read8 (base + BitVec.ofNat 64 j)) = _
    rw [view_mem,restricted_read8]
    exact entry.image j hj
  have localGrants : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base localCPU := by
    obtain ⟨aligned,executable⟩ := wrapper_grants align entry
    exact ⟨aligned,by rw [view_mem, restricted_exec entry.held]; exact executable⟩
  have localReplay := fragment_replay checked (show localCPU.pc = _ from pc)
    image localGrants (grants localCPU)
  have permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope localCPU.mem := by
    change Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (view scope s).mem
    rw [view_mem]
    exact restricted_scope _ _
  have access := localReplay.borrowed_accesses permissions
  rw [trace (show localCPU.pc = s.pc from rfl)] at access
  obtain ⟨out,scheduled,same⟩ := replay.scheduled env tick agreement
    (fun e he a ha => within_scope (access e he a ha)) placed.held
  obtain ⟨final,run,observed,stable⟩ := scheduled.to_sail wrapper_sail_image placed ram access board state
  exact ⟨final,out,run,observed,stable,same,access⟩

theorem retire_field_launch_ambient {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat}
    {s actual : CPU} {machine : Machine} (i : Fin 10)
    (pc : s.pc = base + (fieldSite i).offset) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (agreement : BorrowAgreement scope.protected s actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (fieldLaunch i) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded (fieldLaunch i) s) out ∧
      (∀ p, scope.protected p → out.mem.cells p = actual.mem.cells p) ∧
      ∀ e ∈ observations (fieldLaunch i) s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have atOffset : s.pc = base + BitVec.ofNat 64 (fieldSite i).offset.toNat := by simpa using pc
  obtain ⟨final,out,run,observed,stable,same,access⟩ :=
    retire_launch (tick := tick) (field_launch_checked i) atOffset align entry placed agreement
      (field_launch_grants i) (field_launch_public i) ram board state
  exact ⟨final,out,run,observed,stable,same,
    fun p held => (same.memory p held).symm.trans
      ((congrArg (·.cells p) (field_entry i base s pc).memory).trans (agreement.memory p held)),access⟩

theorem retire_scalar_launch_ambient {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat}
    {s actual : CPU} {machine : Machine} (again : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again)) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (agreement : BorrowAgreement scope.protected s actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (scalarEntry again) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded (scalarEntry again) s) out ∧
      (∀ p, scope.protected p → out.mem.cells p = actual.mem.cells p) ∧
      ∀ e ∈ observations (scalarEntry again) s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  obtain ⟨final,out,run,observed,stable,same,access⟩ :=
    retire_launch (tick := tick) (scalar_entry_checked again) pc align entry placed agreement
      (scalar_launch_grants again) (scalar_launch_observations again) ram board state
  exact ⟨final,out,run,observed,stable,same,
    fun p held => (same.memory p held).symm.trans
      ((congrArg (·.cells p) (scalar_entry again base s pc).memory).trans (agreement.memory p held)),access⟩

#print axioms retire_scalar_launch_ambient
#print axioms retire_field_launch_ambient

end Crypto.BlsG1InSubgroup.RISCV64
