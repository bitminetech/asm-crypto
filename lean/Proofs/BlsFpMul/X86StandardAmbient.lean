import Proofs.BlsFpMul.X86StandardEqual
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFpMul.X86_64.StandardCall.Ambient

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

/-- Native caller memory and permission premises for the multiply leaf. -/
structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded base cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (leftRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion base).base.toNat % 8 = 0
  codeExtent : (codeRegion base).Valid
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  left : Readable (leftRegion cpu) authority
  right : Readable (rightRegion cpu) authority
  pool : Readable (poolRegion base) authority
  stackExtent : (stackRegion cpu).Valid
  stackResult : (stackRegion cpu).Disjoint (resultRegion cpu)
  scratch : Readable (scratchRegion cpu) authority
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  scratchLeft : (scratchRegion cpu).Disjoint (leftRegion cpu)
  scratchRight : (scratchRegion cpu).Disjoint (rightRegion cpu)
  scratchPool : (scratchRegion cpu).Disjoint (poolRegion base)
  link : Readable (linkRegion cpu) authority
  resultExtent : (resultRegion cpu).Valid
  resultWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  modulusImage : modulusWords cpu base = Crypto.BlsFpNeg.modulusWords
  inverseImage : constantWord cpu base 48 = BitVec.ofNat 64 negInverse
  leftAlias : (resultRegion cpu).Disjoint (leftRegion cpu)
  rightAlias : (resultRegion cpu).Disjoint (rightRegion cpu)
  rightBound : (readLimbs cpu.mem (rightRegion cpu).base).value < Crypto.BlsFpNeg.modulus

  outputCode : (resultRegion cpu).Disjoint (codeRegion base)
  outputPool : (resultRegion cpu).Disjoint (poolRegion base)
  scratchCode : (scratchRegion cpu).Disjoint (codeRegion base)

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (callScope base c.cpu)

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (callScope base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (callScope base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ (codeRegion base).Contains p⟩

private def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu
    pc := c.pc
    live := c.live
    code := c.code
    stackAligned := c.stackAligned
    leftAligned := c.leftAligned
    rightAligned := c.rightAligned
    resultAligned := c.resultAligned
    poolAligned := c.poolAligned
    codeExtent := c.codeExtent
    stackExtent := c.stackExtent
    stackResult := c.stackResult
    scratchLeft := c.scratchLeft
    scratchRight := c.scratchRight
    scratchPool := c.scratchPool
    resultExtent := c.resultExtent
    returnCanonical := c.returnCanonical
    modulusImage := c.modulusImage
    inverseImage := c.inverseImage
    leftAlias := c.leftAlias
    rightAlias := c.rightAlias
    rightBound := c.rightBound

    authority := clippedAuthority c
    codeAccess := fun p hp => ⟨(c.codeAccess p hp).1, (c.codeAccess p hp).2, hp⟩
    executableReadOnly := fun p hx hw => hw.2.elim
      (fun ho => c.outputCode p ⟨ho, hx.2⟩) (fun hs => c.scratchCode p ⟨hs, hx.2⟩)
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    left := ⟨c.left.extent, ?_⟩
    right := ⟨c.right.extent, ?_⟩
    pool := ⟨c.pool.extent, ?_⟩
    scratch := ⟨c.scratch.extent, ?_⟩
    link := ⟨c.link.extent, ?_⟩
    scratchWrite := ?_
    resultWrite := ?_ }
  · intro p hp
    exact ⟨(c.left.read p hp).1, (c.left.read p hp).2,
      .inl (.inr (.inr (.inr ⟨.inl hp, fun h => c.leftAlias p ⟨h, hp⟩⟩)))⟩
  · intro p hp
    exact ⟨(c.right.read p hp).1, (c.right.read p hp).2,
      .inl (.inr (.inr (.inr ⟨.inr hp, fun h => c.rightAlias p ⟨h, hp⟩⟩)))⟩
  · intro p hp
    exact ⟨(c.pool.read p hp).1, (c.pool.read p hp).2, .inl (.inr (.inl hp))⟩
  · intro p hp
    exact ⟨(c.scratch.read p hp).1, (c.scratch.read p hp).2, .inr (.inr hp)⟩
  · intro p hp
    exact ⟨(c.scratchWrite p hp).1, (c.scratchWrite p hp).2, .inr hp⟩
  · intro p hp
    exact ⟨(c.link.read p hp).1, (c.link.read p hp).2, .inl (.inr (.inr (.inl hp)))⟩
  · intro p hp
    exact ⟨(c.resultWrite p hp).1, (c.resultWrite p hp).2, .inl hp⟩

private theorem clipped_subset {base : Val} (c : Call base) :
    Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

private theorem widen {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event}
    (subset : Subset a b) (walk : ScheduledExecution base a env tick s events t) :
    ScheduledExecution base b env tick s events t := by
  induction walk with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => callScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result c := Result (clipped c)
  stepBound := fun _ => stagedCode.length
  scheduled := fun {base} c env events out => ScheduledExecution base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicPointers a.cpu b.cpu

namespace bls_fp_mul_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, path, native, result, accesses⟩ := scheduled (clipped c) env
    exact ⟨out, events, widen (clipped_subset c) native,
      path.event_count.le, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ accesses e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, pathA, nativeA, _, _⟩ := scheduled (clipped a) envA
    obtain ⟨outB, eventsB, pathB, nativeB, _, _⟩ := scheduled (clipped b) envB
    have trace := pathA.observes.trans ((public_trace (clipped a).inputs (clipped b).inputs same).trans pathB.observes.symm)
    rw [← trace] at nativeB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum,
      ⟨widen (clipped_subset a) nativeA, rfl⟩,
      ⟨widen (clipped_subset b) nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_mul_standard

end Crypto.BlsFpMul.X86_64.StandardCall.Ambient
