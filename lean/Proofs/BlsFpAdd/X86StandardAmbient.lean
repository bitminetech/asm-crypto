import Proofs.BlsFpAdd.X86StandardEqual
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFpAdd.X86_64.Standard

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open X86 Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpSub (addLimbs)
open Crypto.P256.ModAdd.X86_64 (loaded Replay ScheduledExecution)
open Crypto.BlsFpNeg.X86_64 (memoryWords nthWord writeWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)

attribute [local irreducible] run

namespace Ambient

open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

set_option maxRecDepth 12000

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded x86Instructions base cpu
  live : cpu.ms = none
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (entryResultAddr cpu).toNat % 8 = 0
  rightAligned : (entryRightAddr cpu).toNat % 8 = 0
  inputAligned : (entryInputAddr cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : memoryWords cpu (base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) = modulusWords
  leftValid : (memoryWords cpu (entryInputAddr cpu)).value < modulus
  rightValid : (memoryWords cpu (entryRightAddr cpu)).value < modulus
  linkExtent : (stackRegion cpu).Valid
  resultExtent : (fieldRegion (entryResultAddr cpu)).Valid
  inputExtent : (fieldRegion (entryInputAddr cpu)).Valid
  rightExtent : (fieldRegion (entryRightAddr cpu)).Valid
  separatesLeft : (fieldRegion (entryResultAddr cpu)).Disjoint (fieldRegion (entryInputAddr cpu))
  separatesRight : (fieldRegion (entryResultAddr cpu)).Disjoint (fieldRegion (entryRightAddr cpu))
  separatesCode : (fieldRegion (entryResultAddr cpu)).Disjoint (codeRegion base)
  separatesConstant : (fieldRegion (entryResultAddr cpu)).Disjoint (constantRegion base)
  separatesLink : (fieldRegion (entryResultAddr cpu)).Disjoint (stackRegion cpu)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  constantAccess : ∀ p, (constantRegion base).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  inputAccess : ∀ p, (fieldRegion (entryInputAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  rightAccess : ∀ p, (fieldRegion (entryRightAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  readableResult : ∀ p, (fieldRegion (entryResultAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (entryResultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (callScope base c.cpu)

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (callScope base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (callScope base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ (codeRegion base).Contains p⟩

private def clipped {base : Val} (c : Call base) : Invocation base :=
  {
    cpu := c.cpu,
    authority := clippedAuthority c,
    pc := c.pc,
    code := c.code,
    live := c.live,
    stackAligned := c.stackAligned,
    resultAligned := c.resultAligned,
    rightAligned := c.rightAligned,
    inputAligned := c.inputAligned,
    returnCanonical := c.returnCanonical,
    codeExtent := c.codeExtent,
    constantExtent := c.constantExtent,
    constantMatch := c.constantMatch,
    leftValid := c.leftValid,
    rightValid := c.rightValid,
    linkExtent := c.linkExtent,
    resultExtent := c.resultExtent,
    inputExtent := c.inputExtent,
    rightExtent := c.rightExtent,
    separatesLeft := c.separatesLeft,
    separatesRight := c.separatesRight,
    separatesCode := c.separatesCode,
    separatesConstant := c.separatesConstant,
    separatesLink := c.separatesLink,
    codeAccess := fun p hp => ⟨(c.codeAccess p hp).1, (c.codeAccess p hp).2, hp⟩,
    constantAccess := fun p hp => ⟨(c.constantAccess p hp).1, (c.constantAccess p hp).2, .inl (.inl (.inr (.inr hp)))⟩,
    linkAccess := fun p hp => ⟨(c.linkAccess p hp).1, (c.linkAccess p hp).2, .inl (.inl (.inr (.inl hp)))⟩,
    inputAccess := fun p hp => ⟨(c.inputAccess p hp).1, (c.inputAccess p hp).2, .inl (.inr ⟨.inl hp, fun hit => c.separatesLeft p ⟨hit, hp⟩⟩)⟩,
    rightAccess := fun p hp => ⟨(c.rightAccess p hp).1, (c.rightAccess p hp).2, .inl (.inr ⟨.inr hp, fun hit => c.separatesRight p ⟨hit, hp⟩⟩)⟩,
    readableResult := fun p hp => ⟨(c.readableResult p hp).1, (c.readableResult p hp).2, .inr hp⟩,
    writable := fun p hp => ⟨(c.writable p hp).1, (c.writable p hp).2, hp⟩,
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl (.inl h.2))⟩,
    executableReadOnly := fun p hx hw => c.separatesCode p ⟨hw.2, hx.2⟩ }

private theorem clipped_subset {base : Val} (c : Call base) :
    Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

private theorem widen {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event}
    (subset : Subset a b) (walk : ScheduledExecution x86Instructions base a env tick s events t) :
    ScheduledExecution x86Instructions base b env tick s events t := by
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
  stepBound := fun _ => fullCode.length
  scheduled := fun {base} c env events out => ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := EntryPublic a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (stackAddr a.cpu) = b.cpu.mem.readSize .q (stackAddr b.cpu)

namespace bls_fp_add_standard

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduleCall (clipped call) env
    exact ⟨out, events, widen (clipped_subset call) native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduleCall (clipped a) envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduleCall (clipped b) envB
    have trace := entry_public runA runB a.live b.live same.1 a.pc
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum,
      ⟨widen (clipped_subset a) scheduledA, rfl⟩, ⟨widen (clipped_subset b) scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end bls_fp_add_standard

end Ambient
end Crypto.BlsFpAdd.X86_64.Standard
