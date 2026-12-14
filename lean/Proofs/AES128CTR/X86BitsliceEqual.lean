import Proofs.AES128CTR.X86LeafGeometry
import Proofs.AES128CTR.X86SboxScratch
import Proofs.AES128CTR.X86Schedule
import Proofs.AES128CTR.BitsliceReference
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.X86PlatformFrame

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)

def bitsliceDataRegion (s : Cpu) : Region := planeRegion (s.regs.get .rdi)
def bitsliceScratchRegion (s : Cpu) : Region := ⟨leafStack s, 32⟩

def bitsliceDirectionRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

def bitsliceScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeBytes base p ∨ (literalRegion base).Contains p ∨ (bitsliceDirectionRegion s).Contains p
  exclusive p := (bitsliceFrameRegion s).Contains p ∨ (bitsliceDataRegion s).Contains p

structure BitsliceInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = bitslicePC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  codeRights : CtrCodeAuthority base authority
  literals : CtrLiteralsLoaded base cpu.mem
  literalRights : CtrLiteralsAuthority base authority
  directionExtent : (bitsliceDirectionRegion cpu).Valid
  directionAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  directionRead : ∀ p, (bitsliceDirectionRegion cpu).Contains p → Readable authority p
  frameDirection : (bitsliceFrameRegion cpu).Disjoint (bitsliceDirectionRegion cpu)
  dataDirection : (bitsliceDataRegion cpu).Disjoint (bitsliceDirectionRegion cpu)
  returnOutside : ¬(⟨CtrRoutine.bitslice.address base, bitsliceSize⟩ : Region).Contains
    (cpu.mem.readSize .q (cpu.regs.get .rsp))
  frameExtent : (bitsliceFrameRegion cpu).Valid
  dataExtent : (bitsliceDataRegion cpu).Valid
  frameData : (bitsliceFrameRegion cpu).Disjoint (bitsliceDataRegion cpu)
  frameLiteral : (bitsliceFrameRegion cpu).Disjoint (literalRegion base)
  dataLiteral : (bitsliceDataRegion cpu).Disjoint (literalRegion base)
  frameCode : ∀ p, (bitsliceFrameRegion cpu).Contains p → ¬codeBytes base p
  dataCode : ∀ p, (bitsliceDataRegion cpu).Contains p → ¬codeBytes base p
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  dataAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  canonicalData : canonicalSpan (cpu.regs.get .rdi) 63
  canonicalStack : canonicalSpan (leafStack cpu) 39
  frameRead : ∀ p, (bitsliceFrameRegion cpu).Contains p → Readable authority p
  scratchWrite : ∀ p, (bitsliceScratchRegion cpu).Contains p → Writable authority p
  dataRead : ∀ p, (bitsliceDataRegion cpu).Contains p → Readable authority p
  dataWrite : ∀ p, (bitsliceDataRegion cpu).Contains p → Writable authority p

def BitsliceInvocation.proofAuthority {base : Val} (c : BitsliceInvocation base) : Authority :=
  let scope := bitsliceScope base c.cpu
  ⟨fun p => c.authority.readable p ∧ scope.protected p,
   fun p => c.authority.writable p ∧ scope.exclusive p,
   fun p => c.authority.executable p ∧ scope.shared p⟩

private theorem bitslice_code_authority {base : Val} (c : BitsliceInvocation base) :
    CtrCodeAuthority base c.proofAuthority := by
  intro r
  refine ⟨?_, ?_⟩
  · intro i hi
    have used := (c.codeRights r).1 i hi
    exact ⟨used.1, used.2, .inl ⟨r, i, hi, rfl⟩⟩
  · intro p execute write
    rcases execute.2 with code | other
    · rcases write.2 with stack | data
      · exact c.frameCode p stack code
      · exact c.dataCode p data code
    · rcases other with literal | direction
      · rcases write.2 with stack | data
        · exact c.frameLiteral p ⟨stack, literal⟩
        · exact c.dataLiteral p ⟨data, literal⟩
      · rcases write.2 with stack | data
        · exact c.frameDirection p ⟨stack, direction⟩
        · exact c.dataDirection p ⟨data, direction⟩

private theorem bitslice_proof_scoped {base : Val} (c : BitsliceInvocation base) :
    ScopedAuthority (bitsliceScope base c.cpu) c.proofAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

private theorem bitslice_schedule_raw {base : Val} {c : BitsliceInvocation base}
    {env : Crypto.X86_64.Environment (bitsliceScope base c.cpu)} {tick s events out}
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

def BitsliceInvocation.Environment {base : Val} (c : BitsliceInvocation base) :=
  Crypto.X86_64.Environment (bitsliceScope base c.cpu)

private theorem BitsliceInvocation.scratchExtent {base : Val} (c : BitsliceInvocation base) :
    (bitsliceScratchRegion c.cpu).Valid := by
  have h := c.frameExtent
  change (leafStack c.cpu).toNat + 40 ≤ 2 ^ 64 at h
  change (leafStack c.cpu).toNat + 32 ≤ 2 ^ 64
  omega

private theorem BitsliceInvocation.grants {base : Val} (c : BitsliceInvocation base) :
    BitslicePermissions base c.proofAuthority c.cpu := by
  have literals : CtrLiteralsAuthority base c.proofAuthority :=
    ⟨c.literalRights.valid, fun p h => ⟨(c.literalRights.read p h).1, (c.literalRights.read p h).2, .inl (.inr (.inl h))⟩,
      fun p h rights => c.literalRights.immutable p h rights.1⟩
  refine ⟨literals.transpose, literals.bit_immutable, literals.byte_immutable, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact data_write_of_region c.proofAuthority (bitsliceScratchRegion c.cpu) c.scratchExtent (fun p h => ⟨(c.scratchWrite p h).1, (c.scratchWrite p h).2, .inl (by
      change (bitsliceFrameRegion c.cpu).Contains p
      change (leafStack c.cpu).toNat ≤ p.toNat ∧ p.toNat < (leafStack c.cpu).toNat + 32 at h
      change (leafStack c.cpu).toNat ≤ p.toNat ∧ p.toNat < (leafStack c.cpu).toNat + 40
      omega)⟩) _ _ (by
      change 8 * i.val + 8 ≤ 32
      have := i.isLt
      omega)
  · intro i
    exact data_read_of_region c.proofAuthority (bitsliceFrameRegion c.cpu) c.frameExtent (fun p h => ⟨(c.frameRead p h).1, (c.frameRead p h).2, .inr (.inl h)⟩) _ _ (by
      change 8 * i.val + 8 ≤ 40
      have := i.isLt
      omega)
  · intro i
    exact data_read_of_region c.proofAuthority (planeRegion (c.cpu.regs.get .rdi)) c.dataExtent (fun p h => ⟨(c.dataRead p h).1, (c.dataRead p h).2, .inr (.inr h)⟩) _ _ (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega)
  · simpa only [bitsliceDirectionRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      data_read_of_region c.proofAuthority (bitsliceDirectionRegion c.cpu) c.directionExtent
      (fun p h => ⟨(c.directionRead p h).1, (c.directionRead p h).2, .inl (.inr (.inr h))⟩) 0 8 (by change 0 + 8 ≤ 8; decide)
  · intro i
    exact data_write_of_region c.proofAuthority (planeRegion (c.cpu.regs.get .rdi)) c.dataExtent (fun p h => ⟨(c.dataWrite p h).1, (c.dataWrite p h).2, .inr h⟩) _ _ (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega)

private theorem BitsliceInvocation.separation {base : Val} (c : BitsliceInvocation base) :
    BitsliceLeafSeparation c.cpu :=
  bitslice_separation_of_regions base c.cpu (by simpa only [bitslicePC, Nat.add_zero] using c.pc)
    c.frameExtent c.dataExtent c.literalRights.valid c.frameData c.frameLiteral c.directionExtent c.frameDirection

def bitsliceWords (s : Cpu) (address : Val) : Words :=
  fun i => s.mem.readSize .q (laneAddress address i)

structure BitsliceResult {base : Val} (c : BitsliceInvocation base) (out : Cpu) : Prop where
  output : bitsliceWords out (c.cpu.regs.get .rdi) =
    Crypto.Reference.aes128Bitslice (c.cpu.mem.readSize .q (c.cpu.regs.get .rsi) != 0#64) (bitsliceWords c.cpu (c.cpu.regs.get .rdi))
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  outside : ∀ p, (bitsliceScope base c.cpu).protected p →
    ¬(bitsliceDataRegion c.cpu).Contains p → ¬(bitsliceScratchRegion c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

attribute [local irreducible] executeBitslice bitsliceEvents

set_option maxRecDepth 8192 in
private theorem scheduled_bitslice {base : Val} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (bitsliceEvents c.cpu) out ∧
      (bitsliceEvents c.cpu).length ≤ 367 ∧ BitsliceResult c out ∧
      ∀ e ∈ bitsliceEvents c.cpu, CallAccess (bitsliceScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have branches := bitslice_branches_of_image c.image
  have literals := loaded_bitslice_literals base c.cpu.mem c.literals
  have effect := bitslice_leaf_effect c.cpu base c.live (by simpa only [bitslicePC, Nat.add_zero] using c.pc)
    branches literals c.separation c.link
  have native := bitslice_native_observed base c.proofAuthority c.cpu c.live c.pc branches literals
    c.separation c.link c.grants c.code (bitslice_code_authority c)
  dsimp only at effect
  generalize executeBitslice c.cpu = serial at native effect
  obtain ⟨run, bound⟩ := native
  obtain ⟨written, returns, sp, r12, r13, r14, r15, live, kept, zero⟩ := effect
  obtain ⟨mem, scheduled, same, access⟩ :=
    run.scheduled_borrowed env (bitslice_proof_scoped c) (fun _ h => .inl (.inl h))
  have context : platformState serial = platformState c.cpu := run.keeps_platform
  refine ⟨_, bitslice_schedule_raw scheduled, bound, ⟨?_, zero, returns, sp, live, ?_, context, ?_⟩, access⟩
  · funext i
    have preserved : mem.readSize .q (laneAddress (c.cpu.regs.get .rdi) i) =
        serial.mem.readSize .q (laneAddress (c.cpu.regs.get .rdi) i) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact same _ (.inr (.inr (plane_region_byte _ c.dataExtent i ⟨j, hj⟩)))
    change mem.readSize .q _ = _
    rw [preserved, written, read_lane_written, if_pos (List.mem_finRange i)]
    exact congrFun (bitslice_mode_reference (bitsliceWords c.cpu (c.cpu.regs.get .rdi))
      (c.cpu.mem.readSize .q (c.cpu.regs.get .rsi))) i
  · intro i
    fin_cases i
    · exact kept _ (.inl rfl)
    · exact kept _ (.inr rfl)
    · exact r12
    · exact r13
    · exact r14
    · exact r15
  · intro p held outsideData outsideStack
    have apart : 64 ≤ (p - c.cpu.regs.get .rdi).toNat :=
      caller_outside_delta _ c.dataExtent p outsideData
    exact (same p held).trans (by
      rw [written, lane_stores_outside _ _ _ _ _ apart]
      exact leaf_memory_outside _ _ (caller_outside_delta _ c.scratchExtent p outsideStack))

def bitsliceSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := BitsliceInvocation
  Environment := BitsliceInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} c => bitsliceScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := BitsliceResult
  stepBound := fun _ => 367
  scheduled := fun {base} c env events out => CtrScheduledRun base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost => CtrCostedRun base c.authority profile env 0 c.cpu events out cost
  samePublic a b := PublicRegisters bitslicePublicRegisters a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp) ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsi) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsi)

namespace aes128_bitslice

def requirements : Stateless.Requirements := bitsliceSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine bitsliceSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := scheduled_bitslice call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := scheduled_bitslice a envA
    obtain ⟨outB, runB, _, _, _⟩ := scheduled_bitslice b envB
    have masks (c : BitsliceInvocation base) :=
      bitslice_entered_literals base c.cpu c.live
        (by simpa only [bitslicePC, Nat.add_zero] using c.pc)
        (loaded_bitslice_literals base c.cpu.mem c.literals) c.separation
    rw [← bitslice_leaf_public_trace base same.1 a.live b.live a.pc (bitslice_branches_of_image a.image) (masks a) (masks b)
      ((bitslice_entered_direction a.cpu a.live a.separation).trans
        (same.2.2.trans (bitslice_entered_direction b.cpu b.live b.separation).symm))] at runB
    exact ⟨outA, outB, _, _, runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost ran
    exact ran.erase

#print axioms equal

end aes128_bitslice
end Crypto.AES128CTR.X86_64
