import Proofs.AES128CTR.X86ExpandGeometry
import Proofs.AES128CTR.X86Schedule
import Proofs.AES128CTR.X86PlatformFrame
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg)
open EthLib.Cryptography.Aes (roundKey)

def expandScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (expandKeyRegion s).Contains p ∨ codeBytes base p ∨ (literalRegion base).Contains p
  exclusive p := (expandStackRegion s).Contains p ∨ (expandScheduleRegion s).Contains p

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
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  literalRights : CtrLiteralsAuthority base authority
  permissions : ScopedAuthority (expandScope base cpu) authority
  encoded : ∀ i : Fin 16, cpu.mem.read (cpu.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec

structure ExpandResult {base : Val} (call : ExpandInvocation base) (out : Cpu) : Prop where
  link : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  platform : platformState out = platformState call.cpu
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  schedule : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encryptReadPlanes out (expandOutputSlot call.cpu r)) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)
  frame : ∀ p, (expandScope base call.cpu).protected p → ¬(expandStackRegion call.cpu).Contains p →
    ¬(expandScheduleRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem expand_invocation_access {base : Val} (call : ExpandInvocation base) : ExpandLeafAccess base call.cpu :=
  expand_access_of_regions base call.cpu call.key call.layout call.live call.pc call.image call.literals call.encoded

attribute [local irreducible] executeExpand expandEvents

private theorem expand_serial_result {base : Val} (call : ExpandInvocation base)
    (platform : platformState (executeExpand call.cpu) = platformState call.cpu) :
    ExpandResult call (executeExpand call.cpu) := by
  have access := expand_invocation_access call
  obtain ⟨_, sp, ret, live, saved, frame⟩ :=
    expand_leaf_effect base call.cpu call.key call.live call.pc call.link access call.encoded
  refine ⟨ret, sp, live, platform, saved, ?_, ?_⟩
  · exact expand_leaf_ref base call.cpu call.key call.live call.pc call.link access call.encoded
  · intro p _ stack output
    have away := caller_outside_delta _ call.layout.outputValid p output
    have off := caller_outside_delta _ call.layout.stackValid p stack
    exact frame p away (Nat.le_trans (by decide : 656 ≤ 664) off)

private theorem expand_replace_memory {base : Val} (call : ExpandInvocation base) (serial : Cpu) (mem : Mem)
    (result : ExpandResult call serial) (same : KeepsBorrowed (expandScope base call.cpu) serial.mem.read mem.read) :
    ExpandResult call {serial with mem := mem} := by
  refine ⟨result.link, result.stack, result.live, result.platform, result.saved, ?_, ?_⟩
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
    (native : CtrNativeRun base call.authority call.cpu events serial) (result : ExpandResult call serial) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu events out ∧ ExpandResult call out ∧
      ∀ e ∈ events, CallAccess (expandScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, run, same, rights⟩ := native.scheduled_borrowed env call.permissions
    (fun _ h => .inl (.inr (.inl h)))
  exact ⟨_, run, expand_replace_memory call serial mem result same, rights⟩

set_option maxRecDepth 8192 in
theorem expand_scheduled {base : Val} (call : ExpandInvocation base) (env : Environment (expandScope base call.cpu)) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (expandEvents call.cpu) out ∧
      (expandEvents call.cpu).length ≤ expandBudget ∧ ExpandResult call out ∧
      ∀ e ∈ expandEvents call.cpu, CallAccess (expandScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  have access := expand_invocation_access call
  obtain ⟨native, bound⟩ := expand_observed base call.authority s call.key call.live call.pc call.link access
    call.encoded (expand_permissions_of_regions base call.authority s call.regions call.literalRights) call.code call.codeRights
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
