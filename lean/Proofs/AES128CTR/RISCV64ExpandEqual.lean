import Proofs.AES128CTR.RISCV64ExpandGeometry
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Reg memoryEvent)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Poly1305.RISCV64 (PublicFlow reservedStack)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open EthLib.Cryptography.Aes (roundKey)

def expandScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := (expandInputRegion s).Contains p ∨ codeBytes base p ∨ (constantRegion base).Contains p
  exclusive p := (expandStackRegion s).Contains p ∨ (expandScheduleRegion s).Contains p

structure ExpandInvocation (base : BitVec 64) where
  cpu : CPU
  key : AES128Key
  regions : ExpandRegions base cpu
  apart : ExpandSeparation base cpu
  keyApart : (expandInputRegion cpu).Disjoint (expandScheduleRegion cpu)
  pc : cpu.pc = expandPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (expandScope base cpu) cpu.mem
  platform : CtrBoard base cpu (expandScope base cpu)
  encoded : ∀ i : Fin 16, cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec

structure ExpandResult {base : BitVec 64} (call : ExpandInvocation base) (out : CPU) : Prop where
  link : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  schedule : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (readPlanesAt out (expandOutputSlot call.cpu r)) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)
  frame : ∀ p, (expandScope base call.cpu).protected p → ¬(expandStackRegion call.cpu).Contains p →
    ¬(expandScheduleRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem expand_invocation_access {base : BitVec 64} (call : ExpandInvocation base) : ExpandLeafAccess call.cpu :=
  expand_access_of_regions base call.cpu call.key call.pc call.aligned call.regions.layout call.apart call.literals call.encoded

def ExpandInvocation.Environment {base : BitVec 64} (call : ExpandInvocation base) := CtrEnvironment (expandScope base call.cpu)

attribute [local irreducible] executeExpand expandEvents

set_option maxRecDepth 8192 in
theorem expand_scheduled {base : BitVec 64} (call : ExpandInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (expandEvents call.cpu) out ∧
      (expandEvents call.cpu).length ≤ expandBudget ∧ ExpandResult call out ∧
      ∀ e ∈ expandEvents call.cpu, ∀ a ∈ e, CallAccess (expandScope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have access := expand_invocation_access call
  obtain ⟨native, bound⟩ := expand_leaf_observed base s call.key call.pc call.aligned access
    (expand_permissions_of_regions base s call.regions) call.encoded call.code call.executable
  have effect := expand_leaf_effect base s call.key call.pc call.aligned call.link access call.encoded
  have reference := expand_leaf_ref base s call.key call.pc call.aligned call.link access call.encoded
  generalize executeExpand s = serial at native effect reference
  obtain ⟨_, ret, sp, saved, frame⟩ := effect
  obtain ⟨out, run, same, rights⟩ := native.scheduled_borrowed call.permissions env
    (fun _ h => .inl (.inr (.inl h)))
  have reg (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  refine ⟨out, run, bound, ⟨same.pc.symm.trans ret, (reg _).trans sp, fun i => (reg _).trans (saved i),
    fun r platform => (reg r).trans (native.keeps_platform_register call.code r platform), ?_, ?_⟩, rights⟩
  · intro r b
    have planes : readPlanesAt out (expandOutputSlot s r) = readPlanesAt serial (expandOutputSlot s r) := by
      funext i
      apply read64_eq_of_cells
      intro j
      have here := caller_region_contains_offset _ call.regions.scheduleValid (64 * r.val + 8 * i.val + j.val) (by
        change _ < 704
        have := r.isLt
        have := i.isLt
        have := j.isLt
        omega)
      apply (same.memory _ (.inr (.inr ?_))).symm
      simpa only [mixLaneAddress, expandOutputSlot, expandScheduleRegion, BitVec.ofNat_add, BitVec.add_assoc] using here
    rw [planes]
    exact reference r b
  · intro p owned stack output
    have off := caller_outside_delta _ (stackRegion_valid _ _ call.regions.available) p stack
    have floor : (expandStackRegion s).base = expandStack s - 320#64 := by
      change s.reg 2#5 - 672#64 = s.reg 2#5 - 352#64 - 320#64
      rw [BitVec.sub_sub]
      rfl
    change 672 ≤ (p - (expandStackRegion s).base).toNat at off
    rw [floor] at off
    exact (same.memory p owned).symm.trans (frame p (caller_outside_delta _ call.regions.scheduleValid p output) off)

private theorem expand_sail_execution {base : BitVec 64} (call : ExpandInvocation base)
    (env : call.Environment) {events : List (List Access)} {out : CPU}
    (run : CtrScheduledRun base env.schedule 0 call.cpu events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (expandScope base call.cpu) (memoryEvent a)) :
    call.platform.SystemExecution env events out :=
  call.platform.execute_preserves_system call.code run (fun _ h => .inl (.inr (.inl h))) rights

def expandSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ExpandInvocation
  Environment := ExpandInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => expandScope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ExpandResult
  stepBound _ := expandBudget
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.SystemExecution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.SystemExecution env events out
  samePublic a b := PublicFlow expandCallPublicRegisters a.cpu b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace aes128_expand

def requirements : Stateless.Requirements := expandSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine expandSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := expand_scheduled call env
    refine ⟨out, _, ⟨ran, expand_sail_execution call env ran rights⟩, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, rightsA⟩ := expand_scheduled a envA
    obtain ⟨outB, traceB, _, _, rightsB⟩ := expand_scheduled b envB
    have sameTrace := expand_public_trace base same.1 a.pc a.aligned a.key b.key
      (expand_invocation_access a).body (expand_invocation_access b).body a.encoded b.encoded
    have sailA := expand_sail_execution a envA traceA rightsA
    have sailB := expand_sail_execution b envB traceB rightsB
    rw [← sameTrace] at traceB sailB
    exact ⟨outA, outB, expandEvents a.cpu, profile.traceCost (expandEvents a.cpu),
      ⟨traceA.costed profile, sailA⟩, ⟨traceB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost ran
    exact ⟨ran.1.erase, ran.2⟩

end aes128_expand
end Crypto.AES128CTR.RISCV64
