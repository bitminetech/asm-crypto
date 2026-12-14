import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.AES128CTR.RISCV64ExpandGeometry
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Reg BorrowAgreement memoryEvent)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot within_scope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_exec restricted_read8)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Keccak256 (byteLength)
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
  literals : CtrLiteralBytes base cpu.mem
  returnOutside : ¬(⟨CtrRoutine.expand.address base, byteLength expandInstructions⟩ : Region).Contains (cpu.reg 1#5)
  ownership : ∀ p, (expandScope base cpu).exclusive p → ¬(expandScope base cpu).shared p
  platform : CtrBoard base cpu (expandScope base cpu)
  encoded : ∀ i : Fin 16, cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec

structure ExpandResult {base : BitVec 64} (call : ExpandInvocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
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

private theorem expand_owned {base : BitVec 64} (c : ExpandInvocation base) :
    ∀ e ∈ expandEvents c.cpu, ∀ a ∈ e, CallAccess (expandScope base c.cpu) (memoryEvent a) := by
  let scope := expandScope base c.cpu
  let v := c.cpu.write (restrictMem scope c.cpu.mem)
  have executable : CodeExecutable base v := by
    intro r
    refine ⟨(c.executable r).align, ?_⟩
    change (restrictMem scope c.cpu.mem).canExec (r.address base) (byteLength r.bytes) = true
    have held (i : Nat) (hi : i < byteLength r.bytes) :
        scope.protected (r.address base + BitVec.ofNat 64 i) := .inl (.inr (.inl ⟨r, i, by omega, rfl⟩))
    rw [restricted_exec held]
    exact (c.executable r).executable
  have code : CtrCodeLoaded base v.mem := by
    refine ⟨?_, ?_⟩
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 scope c.cpu.mem _)).trans (c.code.bytes r i hi)
    · intro r i hi
      have ex := Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _ |>.mp (executable r).executable i hi
      change (v.mem.perm _).x = true at ex
      simp [ex]
  let regions : ExpandRegions base v :=
    { c.regions with
      stackRead := fun p h => restrict_byte_read (.inr (.inl h)) (c.regions.stackRead p h)
      stackWrite := fun p h => restrict_byte_write (.inl h) (c.regions.stackWrite p h)
      inputRead := fun p h => restrict_byte_read (.inl (.inl h)) (c.regions.inputRead p h)
      scheduleRead := fun p h => restrict_byte_read (.inr (.inr h)) (c.regions.scheduleRead p h)
      scheduleWrite := fun p h => restrict_byte_write (.inr h) (c.regions.scheduleWrite p h)
      constRead := fun p h => restrict_byte_read (.inl (.inr (.inr h))) (c.regions.constRead p h) }
  have encoded : ∀ i : Fin 16, v.mem.read8 (v.reg 10#5 + BitVec.ofNat 64 i.val) = c.key[i].toBitVec :=
    fun i => (restricted_read8 scope _ _).trans (c.encoded i)
  have literals : CtrLiteralBytes base v.mem :=
    ⟨fun i => (restricted_read8 scope _ _).trans (c.literals.bytes i)⟩
  have apart : ExpandSeparation base v :=
    ⟨c.apart.stackInput, c.apart.stackSchedule, c.apart.stackConstants, c.apart.scheduleConstants⟩
  have access := expand_access_of_regions base v c.key c.pc c.aligned regions.layout apart literals encoded
  have observed := (expand_leaf_observed base v c.key c.pc c.aligned access
    (expand_permissions_of_regions base v regions) encoded code executable).1
  have rights := observed.borrowed_accesses (restricted_scope scope c.cpu.mem)
  have same := expand_public_trace base (s := v) (t := c.cpu) ⟨rfl, fun _ _ => rfl⟩
    c.pc c.aligned c.key c.key access.body (expand_invocation_access c).body encoded c.encoded
  rwa [same] at rights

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
  have status := expand_status_zero s
  have rights := expand_owned call
  generalize executeExpand s = serial at native effect reference status
  obtain ⟨_, ret, sp, saved, frame⟩ := effect
  obtain ⟨out, run, same⟩ := native.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (rights e he a ha))
    (fun r i fit => .inl (.inr (.inl ⟨r, i, by omega, rfl⟩)))
  have reg (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  refine ⟨out, run, bound, ⟨(reg _).trans status, same.pc.symm.trans ret, (reg _).trans sp, fun i => (reg _).trans (saved i),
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

theorem expand_sail_execution {base : BitVec 64} (call : ExpandInvocation base)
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
