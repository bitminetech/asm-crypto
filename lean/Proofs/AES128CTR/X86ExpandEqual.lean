import Proofs.AES128CTR.X86ExpandGeometry
import Proofs.AES128CTR.X86Schedule
import Proofs.AES128CTR.X86PlatformFrame
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.X86_64 (Readable)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg)
open EthLib.Cryptography.Aes (roundKey)

def expandScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (expandKeyRegion s).Contains p ∨ codeBytes base p ∨ (literalRegion base).Contains p ∨
    ((expandStackRegion s).Contains p ∧ ¬(expandScratchRegion s).Contains p)
  exclusive p := (expandScratchRegion s).Contains p ∨ (expandScheduleRegion s).Contains p

structure ExpandInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  key : AES128Key
  regions : ExpandRegions authority cpu
  layout : ExpandLayout base cpu
  keyApart : (expandKeyRegion cpu).Disjoint (expandScheduleRegion cpu)
  keyAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  outputAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  pc : cpu.rip = expandPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeExec : ∀ (r : CtrRoutine) (i : Nat), i < Crypto.Keccak256.byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 i)
  literals : CtrLiteralsLoaded base cpu.mem
  literalRead : ∀ p, (literalRegion base).Contains p → Readable authority p
  ownership : ∀ p, (expandScope base cpu).exclusive p → ¬(expandScope base cpu).shared p
  returnOutside : ¬(⟨CtrRoutine.expand.address base, Crypto.Keccak256.byteLength expandInstructions⟩ : Region).Contains
    (cpu.mem.readSize .q (cpu.regs.get .rsp))
  encoded : ∀ i : Fin 16, cpu.mem.read (cpu.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec

def ExpandInvocation.proofAuthority {base : Val} (c : ExpandInvocation base) : Authority :=
  let scope := expandScope base c.cpu
  ⟨fun p => c.authority.readable p ∧ scope.protected p,
   fun p => c.authority.writable p ∧ scope.exclusive p,
   fun p => c.authority.executable p ∧ scope.shared p⟩

private theorem expand_code_authority {base : Val} (c : ExpandInvocation base) :
    CtrCodeAuthority base c.proofAuthority := by
  intro r
  refine ⟨?_, fun p execute write => c.ownership p write.2 execute.2⟩
  intro i hi
  have used := c.codeExec r i hi
  exact ⟨used.1, used.2, .inr (.inl ⟨r, i, hi, rfl⟩)⟩

private theorem expand_proof_scoped {base : Val} (c : ExpandInvocation base) :
    ScopedAuthority (expandScope base c.cpu) c.proofAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

private theorem expand_schedule_raw {base : Val} {c : ExpandInvocation base}
    {env : Crypto.X86_64.Environment (expandScope base c.cpu)} {tick s events out}
    (run : CtrScheduledRun base c.proofAuthority env tick s events out) :
    CtrScheduledRun base c.authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants safe _ later =>
    refine .step live fetched form seen ⟨?_, ?_⟩ safe later
    · intro p hp
      exact ⟨(grants.1 p hp).1, (grants.1 p hp).2.1⟩
    · intro a ha p hp
      obtain ⟨canonical, grant⟩ := grants.2 a ha p hp
      refine ⟨canonical, ?_⟩
      cases flag : a.write <;> rw [flag] at grant <;> exact grant.1

private theorem expand_proof_regions {base : Val} (c : ExpandInvocation base) :
    ExpandRegions c.proofAuthority c.cpu := by
  refine ⟨c.regions.stackValid, c.regions.keyValid, c.regions.outputValid, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    refine ⟨(c.regions.stackRead p h).1, (c.regions.stackRead p h).2, ?_⟩
    by_cases scratch : (expandScratchRegion c.cpu).Contains p
    · exact .inr (.inl scratch)
    · exact .inl (.inr (.inr (.inr ⟨h, scratch⟩)))
  · intro p h
    exact ⟨(c.regions.stackWrite p h).1, ⟨(c.regions.stackWrite p h).2, .inl h⟩⟩
  · intro p h
    exact ⟨(c.regions.keyRead p h).1, (c.regions.keyRead p h).2, .inl (.inl h)⟩
  · intro p h
    exact ⟨(c.regions.outputRead p h).1, (c.regions.outputRead p h).2, .inr (.inr h)⟩
  · intro p h
    exact ⟨(c.regions.outputWrite p h).1, ⟨(c.regions.outputWrite p h).2, .inr h⟩⟩

private theorem expand_proof_literals {base : Val} (c : ExpandInvocation base) :
    CtrLiteralsAuthority base c.proofAuthority := by
  refine ⟨c.layout.literalsValid, ?_, ?_⟩
  · intro p h
    exact ⟨(c.literalRead p h).1, (c.literalRead p h).2, .inl (.inr (.inr (.inl h)))⟩
  · intro p h writable
    exact c.ownership p writable.2 (.inr (.inr (.inl h)))

structure ExpandResult {base : Val} (call : ExpandInvocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  link : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  platform : platformState out = platformState call.cpu
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  schedule : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encryptReadPlanes out (expandOutputSlot call.cpu r)) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)
  frame : ∀ p, (expandScope base call.cpu).protected p → ¬(expandScratchRegion call.cpu).Contains p →
    ¬(expandScheduleRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem expand_invocation_access {base : Val} (call : ExpandInvocation base) : ExpandLeafAccess base call.cpu :=
  expand_access_of_regions base call.cpu call.key call.layout call.live call.pc call.image call.literals call.encoded

attribute [local irreducible] executeExpand expandEvents

private theorem expand_serial_result {base : Val} (call : ExpandInvocation base)
    (platform : platformState (executeExpand call.cpu) = platformState call.cpu) :
    ExpandResult call (executeExpand call.cpu) := by
  have access := expand_invocation_access call
  obtain ⟨status, _, sp, ret, live, saved, frame⟩ :=
    expand_leaf_effect_with_status base call.cpu call.key call.live call.pc call.link access call.encoded
  refine ⟨status, ret, sp, live, platform, saved, ?_, ?_⟩
  · exact expand_leaf_ref base call.cpu call.key call.live call.pc call.link access call.encoded
  · intro p _ stack output
    have away := caller_outside_delta _ call.layout.outputValid p output
    have off := caller_outside_delta _ (expand_scratch_valid _ call.layout.stackValid) p stack
    exact frame p away off

private theorem expand_replace_memory {base : Val} (call : ExpandInvocation base) (serial : Cpu) (mem : Mem)
    (result : ExpandResult call serial) (same : KeepsBorrowed (expandScope base call.cpu) serial.mem.read mem.read) :
    ExpandResult call {serial with mem := mem} := by
  refine ⟨result.status, result.link, result.stack, result.live, result.platform, result.saved, ?_, ?_⟩
  · intro r b
    have planes : encryptReadPlanes ({serial with mem := mem} : Cpu) (expandOutputSlot call.cpu r) =
        encryptReadPlanes serial (expandOutputSlot call.cpu r) := by
      funext i
      apply Mem.readN_congr _ _ _ 8
      intro j fit
      have here := caller_region_contains_offset _ call.layout.outputValid (64 * r.val + 8 * i.val + j) (by
        change 64 * r.val + 8 * i.val + j < 704
        have := r.isLt
        have := i.isLt
        omega)
      apply same _ (.inr (.inr ?_))
      simpa only [expandOutputSlot, expandScheduleRegion, laneAddress, BitVec.ofNat_add, BitVec.add_assoc] using here
    rw [planes]
    exact result.schedule r b
  · intro p owned stack output
    exact (same p owned).trans (result.frame p owned stack output)

private theorem expand_schedule_from_serial {base : Val} (call : ExpandInvocation base)
    (env : Environment (expandScope base call.cpu)) {serial : Cpu} {events : List Event}
    (native : CtrNativeRun base call.proofAuthority call.cpu events serial) (result : ExpandResult call serial) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu events out ∧ ExpandResult call out ∧
      ∀ e ∈ events, CallAccess (expandScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, run, same, rights⟩ := native.scheduled_borrowed env (expand_proof_scoped call)
    (fun _ h => .inl (.inr (.inl h)))
  exact ⟨_, expand_schedule_raw (c := call) run, expand_replace_memory call serial mem result same, rights⟩

set_option maxRecDepth 8192 in
theorem expand_scheduled {base : Val} (call : ExpandInvocation base) (env : Environment (expandScope base call.cpu)) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (expandEvents call.cpu) out ∧
      (expandEvents call.cpu).length ≤ expandBudget ∧ ExpandResult call out ∧
      ∀ e ∈ expandEvents call.cpu, CallAccess (expandScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  have access := expand_invocation_access call
  obtain ⟨native, bound⟩ := expand_observed base call.proofAuthority s call.key call.live call.pc call.link access
    call.encoded (expand_permissions_of_regions base call.proofAuthority s (expand_proof_regions call) (expand_proof_literals call))
    call.code (expand_code_authority call)
  have serial := expand_serial_result call native.keeps_platform
  obtain ⟨out, scheduled, result, rights⟩ := expand_schedule_from_serial call env native serial
  exact ⟨out, scheduled, bound, result, rights⟩

def expandSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := ExpandInvocation
  Environment := fun {base} call => Environment (expandScope base call.cpu)
  Profile := fun _ => TimingProfile
  scope := fun {base} call => expandScope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ExpandResult
  stepBound _ := expandBudget
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters expandPublicRegisters a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace aes128_expand

def requirements : Stateless.Requirements := expandSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine expandSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := expand_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := expand_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := expand_scheduled b envB
    have sameTrace := expand_public_trace base same.1 a.pc a.live b.live a.key b.key
      (expand_invocation_access a).work (expand_invocation_access b).work a.encoded b.encoded
    rw [← sameTrace] at traceB
    exact ⟨outA, outB, expandEvents a.cpu, profile.traceCost (expandEvents a.cpu),
      traceA.costed profile, traceB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_expand
end Crypto.AES128CTR.X86_64
