import Proofs.BlsG1InSubgroup.RISCVEntryFrame
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Loaded)
open Crypto.HMACSHA256.RISCV64 (within_scope ScopedPermissions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_exec restricted_scope restrict_reads)
open Crypto.BlsG1Double.RISCV64 (loop testCycle ReadWindow)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

private theorem view_image {base : Addr} {s : CPU} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} (entry : ScheduledCode env riscvInstructions base s) :
    Loaded riscvInstructions base (view scope s).mem := by
  intro j hj
  change UInt8.ofBitVec ((view scope s).mem.read8 (base + BitVec.ofNat 64 j)) = _
  rw [view_mem,restricted_read8]
  exact entry.image j hj

private theorem view_code {base : Addr} {s : CPU} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} (entry : ScheduledCode env riscvInstructions base s)
    (align : base.toNat % 2 = 0) : CodeGrants riscvInstructions base (view scope s) := by
  obtain ⟨aligned,executable⟩ := wrapper_grants align entry
  exact ⟨aligned,by rw [view_mem,restricted_exec entry.held]; exact executable⟩

private theorem view_permissions (scope : BorrowScope) (s : CPU) :
    ScopedPermissions scope (view scope s).mem := by
  rw [view_mem]
  exact restricted_scope _ _

theorem Probe.retire_ambient {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s actual : CPU} {machine : Machine} (probe : Probe)
    (pc : s.pc = base + BitVec.ofNat 64 probe.start) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (window : ReadWindow ⟨probe.address s,48⟩ s.mem)
    (valid : (⟨probe.address s,48⟩ : Region).Valid)
    (held : ∀ p, (⟨probe.address s,48⟩ : Region).Contains p → scope.protected p)
    (agreement : BorrowAgreement scope.protected s actual)
    (placed : ScheduledCode env riscvInstructions base actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    let events := observations (probe.args.map .core) s ++ loopObservations testCycle (execute probe.args s) 6
    ∃ final out, SailRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (probe.scanned s) out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  let clipped := view scope s
  have addr : probe.address clipped = probe.address s := by cases probe <;> rfl
  have reads : ReadWindow ⟨probe.address clipped,48⟩ clipped.mem := by
    change ReadWindow ⟨probe.address clipped,48⟩ (view scope s).mem
    rw [addr,view_mem]
    exact restrict_reads valid window held
  have localPath := probe.replay (show clipped.pc = _ from pc) (view_image entry) (view_code entry align)
    (probe_setup_grants probe clipped) (probe_grants probe reads)
  have rights := localPath.borrowed_accesses (view_permissions scope s)
  rw [probe_public probe (s := clipped) (t := s) rfl addr] at rights
  have path := probe.replay pc entry.image (wrapper_grants align entry)
    (probe_setup_grants probe s) (probe_grants probe window)
  obtain ⟨out,run,same⟩ := path.scheduled env tick agreement
    (fun e he a ha => within_scope (rights e he a ha)) placed.held
  obtain ⟨final,retired,view,stable⟩ := run.to_sail wrapper_sail_image placed ram rights board state
  exact ⟨final,out,retired,view,stable,same,rights⟩

theorem retire_compare_ambient {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s actual : CPU} {machine : Machine}
    (pc : s.pc = base + 192#64) (count : s.reg 7#5 = 6#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (left : ReadWindow ⟨s.reg 29#5,48⟩ s.mem) (right : ReadWindow ⟨s.reg 30#5,48⟩ s.mem)
    (leftValid : (⟨s.reg 29#5,48⟩ : Region).Valid) (rightValid : (⟨s.reg 30#5,48⟩ : Region).Valid)
    (leftHeld : ∀ p, (⟨s.reg 29#5,48⟩ : Region).Contains p → scope.protected p)
    (rightHeld : ∀ p, (⟨s.reg 30#5,48⟩ : Region).Contains p → scope.protected p)
    (agreement : BorrowAgreement scope.protected s actual)
    (placed : ScheduledCode env riscvInstructions base actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    let events := loopObservations compareCycle s 6
    ∃ final out, SailRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (loop compareCycle 6 s) out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  let clipped := view scope s
  have readsLeft : ReadWindow ⟨clipped.reg 29#5,48⟩ clipped.mem := by
    change ReadWindow ⟨s.reg 29#5,48⟩ (view scope s).mem
    rw [view_mem]
    exact restrict_reads leftValid left leftHeld
  have readsRight : ReadWindow ⟨clipped.reg 30#5,48⟩ clipped.mem := by
    change ReadWindow ⟨s.reg 30#5,48⟩ (view scope s).mem
    rw [view_mem]
    exact restrict_reads rightValid right rightHeld
  have localPath := compare_replay (show clipped.pc = _ from pc) (show clipped.reg 7#5 = _ from count)
    (view_image entry) (view_code entry align) (compare_grants count readsLeft readsRight)
  have rights := localPath.borrowed_accesses (view_permissions scope s)
  rw [compare_loop_public (s := clipped) (t := s) rfl rfl rfl count count 6 (by decide)] at rights
  have path := compare_replay pc count entry.image (wrapper_grants align entry) (compare_grants count left right)
  obtain ⟨out,run,same⟩ := path.scheduled env tick agreement
    (fun e he a ha => within_scope (rights e he a ha)) placed.held
  obtain ⟨final,retired,view,stable⟩ := run.to_sail wrapper_sail_image placed ram rights board state
  exact ⟨final,out,retired,view,stable,same,rights⟩

#print axioms Probe.retire_ambient
#print axioms retire_compare_ambient

end Crypto.BlsG1InSubgroup.RISCV64
