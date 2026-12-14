import Proofs.AES128CTR.X86EncryptGeometry
import Proofs.AES128CTR.X86EncryptPublicTrace
import Proofs.AES128CTR.X86Schedule
import Proofs.AES128CTR.X86PlatformFrame
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (AES128Schedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.X86_64 (Readable)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg)
open EthLib.Cryptography.Aes (cipher roundKey)

def encrypt4Scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (encryptScheduleRegion s).Contains p ∨ codeBytes base p ∨ (literalRegion base).Contains p ∨
    ((encryptStackRegion s).Contains p ∧ ¬(encryptScratchRegion s).Contains p)
  exclusive p := (encryptScratchRegion s).Contains p ∨ (encryptBufferRegion s).Contains p

structure Encrypt4Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  schedule : AES128Schedule
  regions : Encrypt4Regions authority cpu
  layout : Encrypt4Layout base cpu
  bufferAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  scheduleAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  pc : cpu.rip = encryptPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeExec : ∀ (r : CtrRoutine) (i : Nat), i < Crypto.Keccak256.byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 i)
  literals : CtrLiteralsLoaded base cpu.mem
  literalRead : ∀ p, (literalRegion base).Contains p → Readable authority p
  ownership : ∀ p, (encrypt4Scope base cpu).exclusive p → ¬(encrypt4Scope base cpu).shared p
  returnOutside : ¬(⟨CtrRoutine.encrypt.address base, Crypto.Keccak256.byteLength encrypt4Instructions⟩ : Region).Contains
    (cpu.mem.readSize .q (cpu.regs.get .rsp))
  represented : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encrypt4Keys cpu r) b = roundKey (Nr := 10) schedule r.val (by omega)

def Encrypt4Invocation.proofAuthority {base : Val} (c : Encrypt4Invocation base) : Authority :=
  let scope := encrypt4Scope base c.cpu
  ⟨fun p => c.authority.readable p ∧ scope.protected p,
   fun p => c.authority.writable p ∧ scope.exclusive p,
   fun p => c.authority.executable p ∧ scope.shared p⟩

private theorem encrypt4_code_authority {base : Val} (c : Encrypt4Invocation base) :
    CtrCodeAuthority base c.proofAuthority := by
  intro r
  refine ⟨?_, fun p execute write => c.ownership p write.2 execute.2⟩
  intro i hi
  have used := c.codeExec r i hi
  exact ⟨used.1, used.2, .inr (.inl ⟨r, i, hi, rfl⟩)⟩

private theorem encrypt4_proof_scoped {base : Val} (c : Encrypt4Invocation base) :
    ScopedAuthority (encrypt4Scope base c.cpu) c.proofAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

private theorem encrypt4_schedule_raw {base : Val} {c : Encrypt4Invocation base}
    {env : Crypto.X86_64.Environment (encrypt4Scope base c.cpu)} {tick s events out}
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

private theorem encrypt4_proof_regions {base : Val} (c : Encrypt4Invocation base) :
    Encrypt4Regions c.proofAuthority c.cpu := by
  refine ⟨c.regions.stackValid, c.regions.bufferValid, c.regions.scheduleValid, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    refine ⟨(c.regions.stackRead p h).1, (c.regions.stackRead p h).2, ?_⟩
    by_cases scratch : (encryptScratchRegion c.cpu).Contains p
    · exact .inr (.inl scratch)
    · exact .inl (.inr (.inr (.inr ⟨h, scratch⟩)))
  · intro p h
    exact ⟨(c.regions.stackWrite p h).1, ⟨(c.regions.stackWrite p h).2, .inl h⟩⟩
  · intro p h
    exact ⟨(c.regions.bufferRead p h).1, (c.regions.bufferRead p h).2, .inr (.inr h)⟩
  · intro p h
    exact ⟨(c.regions.bufferWrite p h).1, ⟨(c.regions.bufferWrite p h).2, .inr h⟩⟩
  · intro p h
    exact ⟨(c.regions.scheduleRead p h).1, (c.regions.scheduleRead p h).2, .inl (.inl h)⟩

private theorem encrypt4_proof_literals {base : Val} (c : Encrypt4Invocation base) :
    CtrLiteralsAuthority base c.proofAuthority := by
  refine ⟨c.layout.literalsValid, ?_, ?_⟩
  · intro p h
    exact ⟨(c.literalRead p h).1, (c.literalRead p h).2, .inl (.inr (.inr (.inl h)))⟩
  · intro p h writable
    exact c.ownership p writable.2 (.inr (.inr (.inl h)))

structure Encrypt4Result {base : Val} (call : Encrypt4Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  link : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  platform : platformState out = platformState call.cpu
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  blocks : ∀ b : Fin 4, blockInWords (encryptReadPlanes out (encrypt4Buffer call.cpu)) b =
    cipher 10 call.schedule (blockInWords (encryptReadPlanes call.cpu (encrypt4Buffer call.cpu)) b)
  frame : ∀ p, (encrypt4Scope base call.cpu).protected p → ¬(encryptScratchRegion call.cpu).Contains p →
    ¬(encryptBufferRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem encrypt4_invocation_access {base : Val} (call : Encrypt4Invocation base) : Encrypt4Access base call.cpu :=
  encrypt4_access_of_regions base call.cpu call.live call.pc call.layout call.image call.literals

attribute [local irreducible] executeEncrypt4 encrypt4Events

private theorem encrypt4_serial_result {base : Val} (call : Encrypt4Invocation base)
    (platform : platformState (executeEncrypt4 call.cpu) = platformState call.cpu) :
    Encrypt4Result call (executeEncrypt4 call.cpu) := by
  obtain ⟨words, status, sp, ret, live, saved, frame⟩ :=
    encrypt4_leaf_effect_with_status base call.cpu call.live call.pc (encrypt4_invocation_access call) call.link
  refine ⟨status, ret, sp, live, platform, saved, ?_, ?_⟩
  · intro b
    rw [words]
    exact encryptWords_block _ _ _ b (fun r => call.represented r b)
  · intro p _ stack output
    have away := caller_outside_delta _ call.layout.dataValid p output
    have off := caller_outside_delta _ (encrypt_scratch_valid _ call.layout.stackValid) p stack
    exact frame p away off

private theorem encrypt4_schedule_serial {base : Val} (call : Encrypt4Invocation base)
    (env : Environment (encrypt4Scope base call.cpu)) {serial : Cpu} {events : List Event}
    (native : CtrNativeRun base call.proofAuthority call.cpu events serial) (effect : Encrypt4Result call serial) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu events out ∧
      Encrypt4Result call out ∧
      ∀ e ∈ events, CallAccess (encrypt4Scope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, run, same, rights⟩ := native.scheduled_borrowed env (encrypt4_proof_scoped call)
    (fun _ h => .inl (.inr (.inl h)))
  refine ⟨_, encrypt4_schedule_raw (c := call) run, ⟨effect.status, effect.link, effect.stack, effect.live, effect.platform, effect.saved, ?_, ?_⟩, rights⟩
  · intro b
    have planes : encryptReadPlanes ({serial with mem := mem} : Cpu) (encrypt4Buffer call.cpu) =
        encryptReadPlanes serial (encrypt4Buffer call.cpu) := by
      funext i
      apply Mem.readN_congr _ _ _ 8
      intro j fit
      have here := caller_region_contains_offset _ call.layout.dataValid (8 * i.val + j) (by
        change 8 * i.val + j < 64
        have := i.isLt
        omega)
      apply same _ (.inr (.inr ?_))
      simpa only [encryptBufferRegion, laneAddress, BitVec.ofNat_add, BitVec.add_assoc] using here
    rw [planes]
    exact effect.blocks b
  · intro p owned stack output
    exact (same p owned).trans (effect.frame p owned stack output)

theorem encrypt4_scheduled {base : Val} (call : Encrypt4Invocation base) (env : Environment (encrypt4Scope base call.cpu)) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (encrypt4Events call.cpu) out ∧
      (encrypt4Events call.cpu).length ≤ encrypt4Budget ∧ Encrypt4Result call out ∧
      ∀ e ∈ encrypt4Events call.cpu, CallAccess (encrypt4Scope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨native, bound⟩ := encrypt4_observed base call.proofAuthority call.cpu call.live call.pc
    (encrypt4_invocation_access call) call.link
    (encrypt_permissions_of_regions base call.proofAuthority call.cpu (encrypt4_proof_regions call)
      (encrypt4_proof_literals call)) call.code (encrypt4_code_authority call)
  obtain ⟨out, run, effect, rights⟩ :=
    encrypt4_schedule_serial call env native (encrypt4_serial_result call native.keeps_platform)
  exact ⟨out, run, bound, effect, rights⟩

def encrypt4Specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Encrypt4Invocation
  Environment := fun {base} call => Environment (encrypt4Scope base call.cpu)
  Profile := fun _ => TimingProfile
  scope := fun {base} call => encrypt4Scope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Encrypt4Result
  stepBound _ := encrypt4Budget
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters encrypt4PublicRegisters a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace aes128_encrypt4

def requirements : Stateless.Requirements := encrypt4Specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine encrypt4Specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := encrypt4_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := encrypt4_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := encrypt4_scheduled b envB
    have sameTrace := encrypt4_public_trace base same.1 a.pc a.live b.live
      (encrypt4_invocation_access a) (encrypt4_invocation_access b)
    rw [← sameTrace] at traceB
    exact ⟨outA, outB, encrypt4Events a.cpu, profile.traceCost (encrypt4Events a.cpu),
      traceA.costed profile, traceB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_encrypt4
end Crypto.AES128CTR.X86_64
