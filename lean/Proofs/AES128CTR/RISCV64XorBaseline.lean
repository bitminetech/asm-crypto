import Proofs.AES128CTR.RISCV64CtrGeometry
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.RISCV64SailImages

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.Reference (AES128Schedule aes128CtrXor aes128CtrXor_size)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.ChaCha20 (atByte)

def xorScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := (ctrKeyRegion s).Contains p ∨ (ctrCounterRegion s).Contains p ∨
    (ctrSourceRegion s).Contains p ∨ codeBytes base p ∨ (constantRegion base).Contains p
  exclusive p := (ctrStackRegion s).Contains p ∨ (ctrTargetRegion s).Contains p

structure XorInvocation (base : BitVec 64) where
  cpu : CPU
  input : ByteArray
  schedule : AES128Schedule
  regions : CtrXorRegions base cpu
  apart : CtrXorSeparation base cpu
  pc : cpu.pc = ctrXorPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  permissions : ScopedPermissions (xorScope base cpu) cpu.mem
  platform : CtrBoard base cpu (xorScope base cpu)
  length : input.size = (cpu.reg 14#5).toNat
  encoded : ∀ i (fit : i < input.size), cpu.mem.read8 (atByte (cpu.reg 12#5) i) = input[i].toBitVec
  represented : CtrXorSchedule cpu schedule
  mode : cpu.reg 15#5 = 0#64 ∨ cpu.reg 15#5 = 1#64

def XorInvocation.Environment {base : BitVec 64} (call : XorInvocation base) := CtrEnvironment (xorScope base call.cpu)

def XorInvocation.bound {base : BitVec 64} (call : XorInvocation base) : Nat :=
  79 + (344 + encrypt4Budget) * ((call.input.size + 63) / 64)

def XorInvocation.reference {base : BitVec 64} (call : XorInvocation base) : ByteArray :=
  let counter := Vector.ofFn (fun i : Fin 16 => UInt8.ofBitVec (call.cpu.mem.read8 (atByte (call.cpu.reg 11#5) i.val)))
  aes128CtrXor call.schedule counter call.input (if call.cpu.reg 15#5 = 0#64 then .full else .low32)

structure XorResult {base : BitVec 64} (call : XorInvocation base) (out : CPU) : Prop where
  link : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Crypto.RISCV64.Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  bytes : ∀ i (fit : i < call.input.size), out.mem.read8 (atByte (call.cpu.reg 13#5) i) =
    (call.reference[i]'(by rwa [XorInvocation.reference, aes128CtrXor_size])).toBitVec
  frame : ∀ p, (xorScope base call.cpu).protected p → ¬(ctrStackRegion call.cpu).Contains p →
    ¬(ctrTargetRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

attribute [local irreducible] executeCtrXor ctrXorStart ctrXorEvents

set_option maxRecDepth 8192 in
theorem xor_scheduled {base : BitVec 64} (call : XorInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (ctrXorEvents call.cpu) out ∧
      (ctrXorEvents call.cpu).length ≤ call.bound ∧ XorResult call out ∧
      ∀ e ∈ ctrXorEvents call.cpu, ∀ a ∈ e, CallAccess (xorScope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have access := ctr_xor_separation_of_regions base s call.schedule call.pc call.aligned call.regions.layout
    call.apart call.represented
  have grants := ctr_xor_access_of_regions base s call.schedule call.pc call.aligned access call.regions
  have cipher := ctr_cipher_for_batches_of_regions base s call.schedule call.pc call.aligned access call.regions
  have checked := ctr_xor_observed base s call.schedule call.input encrypt4Budget call.pc call.aligned call.link call.code
    call.executable call.length call.encoded grants cipher
  generalize executeCtrXor s = serial at checked
  obtain ⟨run, size, effect⟩ := checked
  have code (p : BitVec 64) (here : codeBytes base p) : (xorScope base s).protected p :=
    .inl (.inr (.inr (.inr (.inl here))))
  obtain ⟨out, actual, same, allowed⟩ := run.scheduled_borrowed call.permissions env code
  have observed (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  have count : ctrRemaining (ctrXorStart s) = call.input.size :=
    (congrArg BitVec.toNat (ctr_xor_entry_effect base s call.pc access.counter).count).trans call.length.symm
  refine ⟨out, actual, ?_, ⟨same.pc.symm.trans effect.link, (observed _).trans effect.stack,
    fun i => (observed _).trans (effect.registers i),
    fun r platform => (observed r).trans (run.keeps_platform_register call.code r platform),
    ?_, ?_⟩, allowed⟩
  · unfold ctrBatches at size
    rw [count] at size
    exact size
  · intro i fit
    have hit : (ctrTargetRegion s).Contains (atByte (s.reg 13#5) i) :=
      caller_region_contains_offset _ call.regions.targetValid _ (by change i < (s.reg 14#5).toNat; rwa [← call.length])
    have p := same.memory _ (.inr (.inr hit))
    rw [read8_of_cell _ p.symm, effect.payload i fit]
    simp only [XorInvocation.reference, readCounter_block, atByte]
    rfl
  · intro p owned off outOfTarget
    have stack := caller_outside_delta _ (Crypto.HMACSHA256.stackRegion_valid _ _ call.regions.available) p off
    have outside := caller_outside_delta _ call.regions.targetValid p outOfTarget
    exact (same.memory p owned).symm.trans (effect.memory p (by rw [call.length]; exact outside) (by
      rw [← ctr_floor]
      exact stack))

private theorem sail_execution {base : BitVec 64} (call : XorInvocation base)
    (env : call.Environment) {events : List (List Access)} {out : CPU}
    (run : CtrScheduledRun base env.schedule 0 call.cpu events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (xorScope base call.cpu) (memoryEvent a)) :
    call.platform.Execution env events out :=
  call.platform.execute call.code run (fun _ h => .inl (.inr (.inr (.inr (.inl h))))) rights

def xorSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := XorInvocation
  Environment := XorInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => xorScope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := XorResult
  stepBound := XorInvocation.bound
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.Execution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.Execution env events out
  samePublic a b := PublicFlow ctrXorPublicRegisters a.cpu b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace aes128_ctr_xor

def requirements : Stateless.Requirements := xorSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine xorSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := xor_scheduled call env
    refine ⟨out, _, ⟨ran,sail_execution call env ran rights⟩, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, rightsA⟩ := xor_scheduled a envA
    obtain ⟨outB, traceB, _, _, rightsB⟩ := xor_scheduled b envB
    have accessA := ctr_xor_separation_of_regions base a.cpu a.schedule a.pc a.aligned a.regions.layout a.apart a.represented
    have accessB := ctr_xor_separation_of_regions base b.cpu b.schedule b.pc b.aligned b.regions.layout b.apart b.represented
    have sameTrace := ctr_xor_public_trace base same.1 a.pc a.aligned a.schedule b.schedule accessA accessB
    have sailA := sail_execution a envA traceA rightsA
    have sailB := sail_execution b envB traceB rightsB
    rw [← sameTrace] at traceB sailB
    exact ⟨outA, outB, ctrXorEvents a.cpu, profile.traceCost (ctrXorEvents a.cpu), ⟨traceA.costed profile,sailA⟩, ⟨traceB.costed profile,sailB⟩⟩
  · intro base call env profile events out cost ran
    exact ⟨ran.1.erase,ran.2⟩

end aes128_ctr_xor
end Crypto.AES128CTR.RISCV64
