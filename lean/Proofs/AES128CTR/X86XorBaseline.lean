import Proofs.AES128CTR.X86CtrGeometry
import Proofs.AES128CTR.X86CtrCipherReplay
import Proofs.AES128CTR.X86Schedule
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess byteView savedReg)
open Crypto.Reference (AES128Schedule CTRIncrement aes128CtrXor aes128CtrXor_size)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.ChaCha20 (atByte)

def xorScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (ctrScheduleRegion s).Contains p ∨ (ctrCounterRegion s).Contains p ∨ (ctrSourceRegion s).Contains p ∨
    codeBytes base p ∨ (literalRegion base).Contains p
  exclusive p := (ctrStackAllocation s).Contains p ∨ (ctrTargetRegion s).Contains p

structure XorInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  mode : CTRIncrement
  input : ByteArray
  schedule : AES128Schedule
  regions : CtrXorRegions authority cpu
  layout : CtrXorLayout base cpu
  pc : cpu.rip = ctrXorPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  literalRights : CtrLiteralsAuthority base authority
  permissions : ScopedAuthority (xorScope base cpu) authority
  length : input.size = (cpu.regs.get .r8).toNat
  encoded : ∀ i (fit : i < input.size), cpu.mem.read (atByte (cpu.regs.get .rdx) i) = input[i].toBitVec
  represented : CtrXorSchedule cpu schedule
  modeWord : cpu.regs.get .r9 = ctrModeWord mode

def XorInvocation.Environment {base : Val} (call : XorInvocation base) :=
  Crypto.X86_64.Environment (xorScope base call.cpu)

def XorInvocation.bound {base : Val} (call : XorInvocation base) : Nat :=
  26 + (229 + encrypt4Budget) * ((call.input.size + 63) / 64)

def XorInvocation.reference {base : Val} (call : XorInvocation base) : ByteArray :=
  let counter := Vector.ofFn (fun i : Fin 16 => UInt8.ofBitVec (call.cpu.mem.read (atByte (call.cpu.regs.get .rsi) i.val)))
  aes128CtrXor call.schedule counter call.input call.mode

structure XorResult {base : Val} (call : XorInvocation base) (out : Cpu) : Prop where
  link : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  bytes : ∀ i (fit : i < call.input.size), out.mem.read (atByte (call.cpu.regs.get .rcx) i) =
    (call.reference[i]'(by rwa [XorInvocation.reference, aes128CtrXor_size])).toBitVec
  frame : ∀ p, (xorScope base call.cpu).protected p → ¬(ctrStackAllocation call.cpu).Contains p →
    ¬(ctrTargetRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem xor_layout {base : Val} (call : XorInvocation base) : CtrXorLeafAccess base call.cpu call.mode call.schedule :=
  ctr_xor_separation_of_regions base call.cpu call.mode call.schedule call.live call.pc call.layout call.modeWord call.image
    call.literals call.represented

attribute [local irreducible] executeCtrXor ctrXorStart ctrXorEvents

set_option maxRecDepth 8192 in
private theorem xor_serial {base : Val} (call : XorInvocation base) :
    ∃ out, CtrNativeRun base call.authority call.cpu (ctrXorEvents call.cpu call.mode) out ∧
      (ctrXorEvents call.cpu call.mode).length ≤ call.bound ∧ XorResult call out := by
  let s := call.cpu
  let a := call.authority
  have access := xor_layout call
  have replay := ctr_xor_access_of_regions base a s call.mode call.schedule call.live call.pc call.modeWord access call.regions
  have cipher (i : Nat) (h : i < ctrBatches (ctrXorStart s)) :
      CtrIterationCipher base a (runCtrBatches (ctrXorStart s) call.mode i) call.mode encrypt4Budget := by
    have r := (ctr_batches_regions base a s call.mode call.schedule call.live call.pc call.modeWord access call.regions i h).2
    exact ctr_cipher_native base a _ call.mode call.codeRights (replay.iteration i h).execute.encrypt
      (encrypt_permissions_of_regions _ _ _ r call.literalRights)
  have native := ctr_xor_observed base a s call.mode call.schedule call.input encrypt4Budget call.live call.pc call.link
    call.modeWord call.length call.encoded replay call.code call.codeRights cipher
  have result := ctr_xor_leaf_effect base s call.mode call.schedule call.input call.live call.pc call.link call.modeWord
    call.length call.encoded access
  dsimp only at result
  generalize executeCtrXor s call.mode = serial at native result
  obtain ⟨run, size⟩ := native
  obtain ⟨bytes, stack, ret, live, saved, frame⟩ := result
  have count : ctrRemaining (ctrXorStart s) = call.input.size :=
    (congrArg BitVec.toNat (ctr_xor_entry_effect base s call.live call.pc access.counter).count).trans call.length.symm
  refine ⟨serial, run, ?_, ⟨ret, stack, live, saved, ?_, ?_⟩⟩
  · unfold ctrBatches at size
    rw [count] at size
    exact size
  · intro i h
    have seen := bytes i h
    rw [readCounter_block] at seen
    exact seen
  · intro p _ off outside
    have stackLimit := caller_outside_delta _ call.layout.stackValid p off
    have targetLimit := caller_outside_delta _ call.layout.targetValid p outside
    exact frame p (by rw [call.length]; exact targetLimit) (Nat.le_trans (by decide : 544 ≤ 552) stackLimit)

theorem xor_scheduled {base : Val} (call : XorInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (ctrXorEvents call.cpu call.mode) out ∧
      (ctrXorEvents call.cpu call.mode).length ≤ call.bound ∧ XorResult call out ∧
      ∀ e ∈ ctrXorEvents call.cpu call.mode, CallAccess (xorScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial, native, n, effect⟩ := xor_serial call
  obtain ⟨mem, path, same, allowed⟩ := native.scheduled_borrowed env call.permissions
    (fun _ here => .inl (.inr (.inr (.inr (.inl here)))))
  refine ⟨_, path, n, ⟨effect.link, effect.stack, effect.live, effect.saved, ?_, ?_⟩, allowed⟩
  · intro i fit
    have inside : (ctrTargetRegion call.cpu).Contains (atByte (call.cpu.regs.get .rcx) i) :=
      caller_region_contains_offset _ call.layout.targetValid _ (by change i < (call.cpu.regs.get .r8).toNat; rwa [← call.length])
    exact (same _ (.inr (.inr inside))).trans (effect.bytes i fit)
  · intro p owned stack target
    exact (same p owned).trans (effect.frame p owned stack target)

def xorSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := XorInvocation
  Environment := XorInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => xorScope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := XorResult
  stepBound := XorInvocation.bound
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters ctrXorPublicRegisters a.cpu b.cpu ∧ a.mode = b.mode ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace aes128_ctr_xor

def requirements : Stateless.Requirements := xorSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine xorSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := xor_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := xor_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := xor_scheduled b envB
    have accessB : CtrXorLeafAccess base b.cpu a.mode b.schedule := same.2.1.symm ▸ xor_layout b
    have sameTrace := ctr_xor_public_trace base a.mode same.1 a.pc a.live b.live a.modeWord
      a.schedule b.schedule (xor_layout a) accessB
    rw [← same.2.1, ← sameTrace] at traceB
    exact ⟨outA, outB, ctrXorEvents a.cpu a.mode, profile.traceCost (ctrXorEvents a.cpu a.mode),
      traceA.costed profile, traceB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_ctr_xor
end Crypto.AES128CTR.X86_64
