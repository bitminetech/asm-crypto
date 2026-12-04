import Proofs.AES128CTR.X86LeafGeometry
import Proofs.AES128CTR.X86MixLeafReplay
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
open Crypto.Poly1305.X86_64 (Readable Writable)

def mixDataRegion (s : Cpu) : Region := planeRegion (s.regs.get .rdi)
def mixKeyRegion (s : Cpu) : Region := planeRegion (s.regs.get .rsi)

def mixFrameRegion (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 72

def mixScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (mixKeyRegion s).Contains p ∨ (linkRegion s).Contains p ∨ codeBytes base p ∨
    (literalRegion base).Contains p
  exclusive p := (mixFrameRegion s).Contains p ∨ (mixDataRegion s).Contains p

structure MixInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = mixPC base 0
  live : cpu.ms = none
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 72 ≤ (cpu.regs.get .rsp).toNat
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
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
  permissions : ScopedAuthority (mixScope base cpu) authority
  ownership : ∀ p, (mixScope base cpu).exclusive p → ¬(mixScope base cpu).shared p

def MixInvocation.Environment {base : Val} (call : MixInvocation base) :=
  Crypto.X86_64.Environment (mixScope base call.cpu)

def MixInvocation.reference {base : Val} (call : MixInvocation base) (block : Fin 4) :=
  aes128Mix (blockInPlanes (readMixPlanes call.cpu .rdi) block)
    (blockInPlanes (readMixPlanes call.cpu .rsi) block) (mixColumnsEnabled call.cpu)

structure MixResult {base : Val} (call : MixInvocation base) (out : Cpu) : Prop where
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

private theorem mix_layout {base : Val} (call : MixInvocation base) : MixLeafAccess base call.cpu :=
  mix_access_of_regions base call.cpu call.live call.image call.literals call.dataValid call.keyValid
    (mix_scratch_valid call) call.linkValid call.literalRights.valid call.scratchData call.keyData call.keyScratch
    call.linkData call.linkScratch call.literalsData call.literalsScratch

set_option maxRecDepth 8192 in
private theorem mix_grants {base : Val} (call : MixInvocation base) : MixPermissions base call.authority call.cpu := by
  let s := call.cpu
  let a := call.authority
  constructor
  · intro off lower upper
    have addr : base + BitVec.ofNat 64 off = (literalRegion base).base + BitVec.ofNat 64 (off - literalsOffset) := by
      simp only [literalRegion, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lower]
    rw [addr]
    exact data_read_of_region a _ call.literalRights.valid call.literalRights.read _ _ (by change _ ≤ 146; omega)
  · exact fun off fit => data_read_of_region a _ call.dataValid call.dataRead off 8 fit
  · intro i
    exact data_write_of_region a _ call.dataValid call.dataWrite (8 * i.val) 8 (by
      have := i.isLt
      change _ ≤ 64
      omega)
  · exact fun off fit => data_read_of_region a _ (mix_scratch_valid call) call.scratchRead off 8 fit
  · exact fun off fit => data_write_of_region a _ (mix_scratch_valid call) call.scratchWrite off 8 fit
  · intro i
    exact data_read_of_region a _ call.keyValid call.keyRead (8 * i.val) 8 (by
      have := i.isLt
      change _ ≤ 64
      omega)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      data_read_of_region a _ call.linkValid call.linkRead 0 8 (by change 0 + 8 ≤ 8; decide)

attribute [local irreducible] executeMix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mix_scheduled {base : Val} (call : MixInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (mixLeafEvents call.cpu) out ∧
      (mixLeafEvents call.cpu).length ≤ 507 ∧ MixResult call out ∧
      ∀ e ∈ mixLeafEvents call.cpu, CallAccess (mixScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  have access := mix_layout call
  obtain ⟨native, count⟩ := mix_leaf_observed base call.authority s call.pc call.live call.returnTarget
    access (mix_grants call) call.code call.codeRights
  obtain ⟨planes, regs, ret, stack, live, frame⟩ := mix_leaf_effect base s access call.pc call.live call.returnTarget
  obtain ⟨mem, path, same, allowed⟩ := native.scheduled_borrowed env call.permissions
    (fun _ here => .inl (.inr (.inr (.inl here))))
  have platform : platformState (executeMix s) = platformState s := native.keeps_platform
  refine ⟨_, path, count, ⟨ret, stack, live, platform, ?_, ?_, ?_⟩, allowed⟩
  · intro i
    fin_cases i <;> exact regs _ (by decide) (by decide) (by decide)
  · intro b
    have read : (fun i => mem.readSize .q (laneAddress (s.regs.get .rdi) i)) = readMixPlanes (executeMix s) .rdi := by
      funext i
      unfold readMixPlanes
      have rdi := regs .rdi (by decide) (by decide) (by decide)
      rw [rdi]
      apply Mem.readN_congr _ _ _ 8
      intro j fit
      exact same _ (.inr (.inr (plane_region_byte _ call.dataValid i ⟨j, fit⟩)))
    change blockInPlanes (fun i => mem.readSize .q (laneAddress (s.regs.get .rdi) i)) b = call.reference b
    rw [read, planes]
    exact mix_round_reference _ _ _ _
  · intro p owned scratchAway dataAway
    have entryRegs := (mix_enter_effect s call.live).1
    have dataBase : (mixEntry s).regs.get .rdi = s.regs.get .rdi := by
      rw [show (mixEntry s).regs = _ from entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdi),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
    have stackBase : (mixEntry s).regs.get .rsp = mixStack s := by
      rw [show (mixEntry s).regs = _ from entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp), Regs.get_set_same]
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
  stepBound _ := 507
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [.rdi, .rsp, .rdx, .rsi] a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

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
    have equalTrace := mix_leaf_public_trace base same.1 a.pc a.live b.live (mix_layout a) (mix_layout b)
    rw [← equalTrace] at runB
    exact ⟨outA, outB, mixLeafEvents a.cpu, profile.traceCost (mixLeafEvents a.cpu), runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

#print axioms equal

end aes128_mix
end Crypto.AES128CTR.X86_64
