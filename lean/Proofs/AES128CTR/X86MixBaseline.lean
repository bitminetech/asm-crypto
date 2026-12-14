import Proofs.AES128CTR.X86LeafGeometry
import Proofs.AES128CTR.X86MixCall
import Proofs.AES128CTR.X86Schedule
import Proofs.AES128CTR.MixReference
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.X86PlatformFrame

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess savedReg platformState)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Reference (aes128Mix)
open Crypto.Poly1305.X86_64 (Readable Writable DataPermitted)
open Crypto.Keccak256 (byteLength)

def mixDataRegion (s : Cpu) : Region := planeRegion (s.regs.get .rdi)
def mixKeyRegion (s : Cpu) : Region := planeRegion (s.regs.get .rsi)

def mixFrameRegion (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 72

def mixSelectorRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 8⟩

def mixScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (mixKeyRegion s).Contains p ∨ (linkRegion s).Contains p ∨ codeBytes base p ∨
    (literalRegion base).Contains p ∨ (mixSelectorRegion s).Contains p
  exclusive p := (mixFrameRegion s).Contains p ∨ (mixDataRegion s).Contains p

structure MixInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = CtrRoutine.mix.address base
  live : cpu.ms = none
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 72 ≤ (cpu.regs.get .rsp).toNat
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeExec : ∀ (routine : CtrRoutine) i, i < byteLength routine.bytes →
    canonical (routine.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (routine.address base + BitVec.ofNat 64 i)
  literals : CtrLiteralsLoaded base cpu.mem
  dataValid : (mixDataRegion cpu).Valid
  keyValid : (mixKeyRegion cpu).Valid
  linkValid : (linkRegion cpu).Valid
  literalRights : CtrLiteralsAuthority base authority
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  scratchData : (mixScratchRegion cpu).Disjoint (mixDataRegion cpu)
  keyData : (mixKeyRegion cpu).Disjoint (mixDataRegion cpu)
  keyScratch : (mixKeyRegion cpu).Disjoint (mixScratchRegion cpu)
  linkData : (linkRegion cpu).Disjoint (mixDataRegion cpu)
  linkScratch : (linkRegion cpu).Disjoint (mixScratchRegion cpu)
  literalsData : (literalRegion base).Disjoint (mixDataRegion cpu)
  literalsScratch : (literalRegion base).Disjoint (mixScratchRegion cpu)
  dataAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  keyAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  dataRead : ∀ p, (mixDataRegion cpu).Contains p → Readable authority p
  dataWrite : ∀ p, (mixDataRegion cpu).Contains p → Writable authority p
  keyRead : ∀ p, (mixKeyRegion cpu).Contains p → Readable authority p
  scratchRead : ∀ p, (mixScratchRegion cpu).Contains p → Readable authority p
  scratchWrite : ∀ p, (mixScratchRegion cpu).Contains p → Writable authority p
  linkRead : ∀ p, (linkRegion cpu).Contains p → Readable authority p
  selectorValid : (mixSelectorRegion cpu).Valid
  selectorAligned : (cpu.regs.get .rdx).toNat % 8 = 0
  selectorRead : ∀ p, (mixSelectorRegion cpu).Contains p → Readable authority p
  returnOutside : ¬(⟨CtrRoutine.mix.address base, byteLength mixInstructions⟩ : Region).Contains
    (cpu.mem.readSize .q (cpu.regs.get .rsp))
  ownership : ∀ p, (mixScope base cpu).exclusive p → ¬(mixScope base cpu).shared p

def MixInvocation.proofAuthority {base : Val} (c : MixInvocation base) : Authority :=
  let scope := mixScope base c.cpu
  ⟨fun p => c.authority.readable p ∧ scope.protected p,
   fun p => c.authority.writable p ∧ scope.exclusive p,
   fun p => c.authority.executable p ∧ scope.shared p⟩

private theorem mix_code_authority {base : Val} (c : MixInvocation base) :
    CtrCodeAuthority base c.proofAuthority := by
  intro r
  refine ⟨?_, fun p execute write => c.ownership p write.2 execute.2⟩
  intro i hi
  have used := c.codeExec r i hi
  exact ⟨used.1, used.2, .inr (.inr (.inl ⟨r, i, hi, rfl⟩))⟩

private theorem mix_proof_scoped {base : Val} (c : MixInvocation base) :
    ScopedAuthority (mixScope base c.cpu) c.proofAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

private theorem mix_schedule_raw {base : Val} {c : MixInvocation base}
    {env : Crypto.X86_64.Environment (mixScope base c.cpu)} {tick s events out}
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

def MixInvocation.Environment {base : Val} (call : MixInvocation base) :=
  Crypto.X86_64.Environment (mixScope base call.cpu)

def MixInvocation.reference {base : Val} (call : MixInvocation base) (block : Fin 4) :=
  aes128Mix (blockInPlanes (readMixPlanes call.cpu .rdi) block)
    (blockInPlanes (readMixPlanes call.cpu .rsi) block) (mixSelector call.cpu != 0#64)

structure MixResult {base : Val} (call : MixInvocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  link : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  platform : platformState out = platformState call.cpu
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  blocks : ∀ block,
    blockInPlanes (fun i => out.mem.readSize .q (laneAddress (call.cpu.regs.get .rdi) i)) block = call.reference block
  frame : ∀ p, (mixScope base call.cpu).protected p → ¬(mixScratchRegion call.cpu).Contains p →
    ¬(mixDataRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem mix_scratch_valid {base : Val} (call : MixInvocation base) :
    (mixScratchRegion call.cpu).Valid := by
  have frame := Crypto.HMACSHA256.stackRegion_valid _ _ call.stackAvailable
  have bound : (Crypto.HMACSHA256.stackRegion (call.cpu.regs.get .rsp) 72).Valid := frame
  change (mixStack call.cpu).toNat + 64 ≤ 2 ^ 64
  change (mixStack call.cpu).toNat + 72 ≤ 2 ^ 64 at bound
  omega

private theorem mix_layout {base : Val} (c : MixInvocation base) : MixLeafAccess base (mixSelected c.cpu) := by
  let z := mixSelected c.cpu
  have data : z.regs.get .rdi = c.cpu.regs.get .rdi := mix_selected_reg _ _ (by decide)
  have key : z.regs.get .rsi = c.cpu.regs.get .rsi := mix_selected_reg _ _ (by decide)
  have sp : z.regs.get .rsp = c.cpu.regs.get .rsp := mix_selected_reg _ _ (by decide)
  have scratch : mixScratchRegion z = mixScratchRegion c.cpu := by unfold mixScratchRegion mixStack; rw [sp]
  have link : linkRegion z = linkRegion c.cpu := by unfold linkRegion; rw [sp]
  apply mix_access_of_regions base z c.live c.image c.literals
  all_goals try simp only [data, key, scratch, link]
  exacts [c.dataValid, c.keyValid, mix_scratch_valid c, c.linkValid, c.literalRights.valid,
    c.scratchData, c.keyData, c.keyScratch, c.linkData, c.linkScratch, c.literalsData, c.literalsScratch]

private theorem mix_selector_grant {base : Val} (c : MixInvocation base) :
    DataPermitted c.proofAuthority ⟨false, c.cpu.regs.get .rdx, 8⟩ := by
  simpa only [mixSelectorRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    data_read_of_region c.proofAuthority (mixSelectorRegion c.cpu) c.selectorValid
      (fun p h => ⟨(c.selectorRead p h).1, (c.selectorRead p h).2, .inl (.inr (.inr (.inr (.inr h))))⟩)
      0 8 (by change 0 + 8 ≤ 8; decide)

set_option maxRecDepth 8192 in
private theorem mix_grants {base : Val} (call : MixInvocation base) : MixPermissions base call.proofAuthority (mixSelected call.cpu) := by
  let s := call.cpu
  let a := call.proofAuthority
  have data : (mixSelected s).regs.get .rdi = s.regs.get .rdi := mix_selected_reg _ _ (by decide)
  have key : (mixSelected s).regs.get .rsi = s.regs.get .rsi := mix_selected_reg _ _ (by decide)
  have sp : (mixSelected s).regs.get .rsp = s.regs.get .rsp := mix_selected_reg _ _ (by decide)
  have scratch : ∀ p, (mixScratchRegion s).Contains p → (mixFrameRegion s).Contains p := by
    intro p h
    change (mixStack s).toNat ≤ p.toNat ∧ p.toNat < (mixStack s).toNat + 64 at h
    change (mixStack s).toNat ≤ p.toNat ∧ p.toNat < (mixStack s).toNat + 72
    omega
  constructor
  all_goals try simp only [data, key, sp, mixStack]
  · intro off lower upper
    have addr : base + BitVec.ofNat 64 off = (literalRegion base).base + BitVec.ofNat 64 (off - literalsOffset) := by
      simp only [literalRegion, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lower]
    rw [addr]
    exact data_read_of_region a _ call.literalRights.valid (fun p h => ⟨(call.literalRights.read p h).1, (call.literalRights.read p h).2, .inl (.inr (.inr (.inr (.inl h))))⟩) _ _ (by change _ ≤ 168; omega)
  · exact fun off fit => data_read_of_region a _ call.dataValid (fun p h => ⟨(call.dataRead p h).1, (call.dataRead p h).2, .inr (.inr h)⟩) off 8 fit
  · intro i
    exact data_write_of_region a _ call.dataValid (fun p h => ⟨(call.dataWrite p h).1, (call.dataWrite p h).2, .inr h⟩) (8 * i.val) 8 (by
      have := i.isLt
      change _ ≤ 64
      omega)
  · exact fun off fit => data_read_of_region a _ (mix_scratch_valid call) (fun p h => ⟨(call.scratchRead p h).1, (call.scratchRead p h).2, .inr (.inl (scratch p h))⟩) off 8 fit
  · exact fun off fit => data_write_of_region a _ (mix_scratch_valid call) (fun p h => ⟨(call.scratchWrite p h).1, (call.scratchWrite p h).2, .inl (scratch p h)⟩) off 8 fit
  · intro i
    exact data_read_of_region a _ call.keyValid (fun p h => ⟨(call.keyRead p h).1, (call.keyRead p h).2, .inl (.inl h)⟩) (8 * i.val) 8 (by
      have := i.isLt
      change _ ≤ 64
      omega)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      data_read_of_region a _ call.linkValid (fun p h => ⟨(call.linkRead p h).1, (call.linkRead p h).2, .inl (.inr (.inl h))⟩) 0 8 (by change 0 + 8 ≤ 8; decide)

attribute [local irreducible] executeMix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mix_scheduled {base : Val} (call : MixInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (mixCallEvents call.cpu) out ∧
      (mixCallEvents call.cpu).length ≤ 509 ∧ MixResult call out ∧
      ∀ e ∈ mixCallEvents call.cpu, CallAccess (mixScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  let z := mixSelected s
  have access := mix_layout call
  obtain ⟨native, count⟩ := mix_call_observed base call.proofAuthority s call.pc call.live
    (mix_selector_grant call) call.returnTarget access (mix_grants call) call.code (mix_code_authority call)
  have data : z.regs.get .rdi = s.regs.get .rdi := mix_selected_reg _ _ (by decide)
  have key : z.regs.get .rsi = s.regs.get .rsi := mix_selected_reg _ _ (by decide)
  have sp : z.regs.get .rsp = s.regs.get .rsp := mix_selected_reg _ _ (by decide)
  have target : canonical (z.mem.readSize .q (z.regs.get .rsp)) = true := by rw [sp]; exact call.returnTarget
  obtain ⟨planes, regs, ret, stack, live, frame, status⟩ :=
    mix_leaf_effect base z access (mix_selected_pc base s call.pc) call.live target
  obtain ⟨mem, path, same, allowed⟩ := native.scheduled_borrowed env (mix_proof_scoped call)
    (fun _ here => .inl (.inr (.inr (.inl here))))
  have platform : platformState (executeMix z) = platformState s := native.keeps_platform
  rw [sp] at ret stack
  refine ⟨_, mix_schedule_raw (c := call) path, count, ⟨status, ret, stack, live, platform, ?_, ?_, ?_⟩, allowed⟩
  · intro i
    fin_cases i <;> exact (regs _ (by decide) (by decide) (by decide)).trans (mix_selected_reg _ _ (by decide))
  · intro b
    have read : (fun i => mem.readSize .q (laneAddress (s.regs.get .rdi) i)) = readMixPlanes (executeMix z) .rdi := by
      funext i
      unfold readMixPlanes
      have rdi := regs .rdi (by decide) (by decide) (by decide)
      rw [rdi, data]
      apply Mem.readN_congr _ _ _ 8
      intro j fit
      exact same _ (.inr (.inr (plane_region_byte _ call.dataValid i ⟨j, fit⟩)))
    change blockInPlanes (fun i => mem.readSize .q (laneAddress (s.regs.get .rdi) i)) b = call.reference b
    have input : readMixPlanes z .rdi = readMixPlanes s .rdi := by unfold readMixPlanes; rw [data]; rfl
    have roundKey : readMixPlanes z .rsi = readMixPlanes s .rsi := by unfold readMixPlanes; rw [key]; rfl
    rw [read, planes, input, roundKey, mix_selected_mode]
    exact mix_round_reference _ _ _ _
  · intro p owned scratchAway dataAway
    have entryRegs := (mix_enter_effect z call.live).1
    have dataBase : (mixEntry z).regs.get .rdi = s.regs.get .rdi := by
      rw [show (mixEntry z).regs = _ from entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdi),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi), data]
    have stackBase : (mixEntry z).regs.get .rsp = mixStack s := by
      rw [show (mixEntry z).regs = _ from entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp), Regs.get_set_same]
      unfold mixStack
      rw [sp]
    exact (same p owned).trans (frame p ⟨by rw [dataBase]; exact caller_outside_delta _ call.dataValid p dataAway,
      fun _ => by rw [stackBase]; exact caller_outside_delta _ (mix_scratch_valid call) p scratchAway⟩)

def mixSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := MixInvocation
  Environment := MixInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => mixScope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := MixResult
  stepBound _ := 509
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [.rdi, .rsp, .rdx, .rsi] a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp) ∧
    mixSelector a.cpu = mixSelector b.cpu

namespace aes128_mix

def requirements : Stateless.Requirements := mixSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine mixSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := mix_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := mix_scheduled a envA
    obtain ⟨outB, runB, _, _, _⟩ := mix_scheduled b envB
    have equalTrace := mix_call_public_trace base same.1 same.2.2 a.pc a.live b.live (mix_layout a) (mix_layout b)
    rw [← equalTrace] at runB
    exact ⟨outA, outB, mixCallEvents a.cpu, profile.traceCost (mixCallEvents a.cpu), runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

#print axioms equal

end aes128_mix
end Crypto.AES128CTR.X86_64
