import Proofs.Ed25519FeMul.X86AmbientSchedule
import Proofs.Ed25519FeMul.X86Public
import Proofs.Ed25519FeMul.X86Result
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.Ed25519.FeMul.X86_64.Standard

open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)
open Crypto.X25519.Add.X86_64 (memoryWords storeWords)
open Crypto.X25519.Mul.X86_64 (stackBase SpanOutside Grants writes_byteView productStack)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted loaded Replay ScheduledExecution)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.ChaCha20.X86_64 (fromReg)
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded instructions base cpu
  live : cpu.ms = none
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  leftAligned : (leftAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  linkExtent : (stackRegion cpu).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  scratchExtent : (scratchRegion cpu).Valid
  scratchCode : (scratchRegion cpu).Disjoint (codeRegion base)
  scratchLink : (scratchRegion cpu).Disjoint (stackRegion cpu)
  scratchLeft : (scratchRegion cpu).Disjoint (fieldRegion (leftAddr cpu))
  scratchRight : (scratchRegion cpu).Disjoint (fieldRegion (rightAddr cpu))
  scratchOutput : (scratchRegion cpu).Disjoint (fieldRegion (resultAddr cpu))
  separatesCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separatesLink : (fieldRegion (resultAddr cpu)).Disjoint (stackRegion cpu)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  leftAccess : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  rightAccess : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  scratchRead : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p
  separateLeft : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  separateRight : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.codeRights {base : Val} (c : Invocation base) :
    CodeAuthority instructions base c.authority := by
  have size : byteLength instructions = 554 := by decide +kernel
  exact ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    c.executableReadOnly⟩

private theorem region_bytes {authority : Authority} (r : Region) (valid : r.Valid) (writing : Bool)
    (rights : ∀ p, r.Contains p → canonical p = true ∧ (if writing then authority.writable p else authority.readable p))
    (i : Nat) (fits : i + 8 ≤ r.bytes) :
    DataPermitted authority ⟨writing, r.base + BitVec.ofNat 64 i, 8⟩ := by
  rintro p ⟨j, hj, rfl⟩
  have bound : j < 8 := hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights _ (caller_region_contains_offset _ valid _ (by omega))

private theorem Invocation.grants {base : Val} (c : Invocation base) :
    Grants c.authority (execute argumentPermutation c.cpu) := by
  obtain ⟨mem, sp, live, out, left, right⟩ := permutation_facts c.cpu c.live
  refine ⟨⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i; rw [left]
    exact region_bytes _ c.leftExtent false c.leftAccess _ (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · intro i; rw [right]
    exact region_bytes _ c.rightExtent false c.rightAccess _ (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · intro i; simp only [stackBase, sp]
    exact region_bytes _ c.scratchExtent false c.scratchRead _ (by change i.val * 8 + 8 ≤ 72; have := i.isLt; omega)
  · intro i; simp only [stackBase, sp]
    exact region_bytes _ c.scratchExtent true c.scratchWrite _ (by change i.val * 8 + 8 ≤ 72; have := i.isLt; omega)
  · intro i; rw [out]
    exact region_bytes _ c.resultExtent true c.writable _ (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · rw [sp]
    rintro p ⟨i, inside, rfl⟩
    exact c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ inside)


private theorem outsideScratch {s : Cpu} (a : Val) (valid : (fieldRegion a).Valid)
    (scratchValid : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint (fieldRegion a)) : SpanOutside a (stackBase s) := by
  intro i j
  let p := a + BitVec.ofNat 64 (8 * i.val + j.val)
  have inArgument : (fieldRegion a).Contains p :=
    caller_region_contains_offset _ valid _ (by change 8 * i.val + j.val < 32; have := i.isLt; have := j.isLt; omega)
  have beyond := caller_outside_delta _ scratchValid p (fun hit => apart p ⟨hit, inArgument⟩)
  change 72 ≤ (p - stackBase s).toNat at beyond
  exact Nat.le_trans (by decide) beyond

private theorem Invocation.leftOutside {base : Val} (c : Invocation base) :
    SpanOutside (leftAddr c.cpu) (stackBase c.cpu) :=
  outsideScratch _ c.leftExtent c.scratchExtent c.scratchLeft

private theorem Invocation.rightOutside {base : Val} (c : Invocation base) :
    SpanOutside (rightAddr c.cpu) (stackBase c.cpu) :=
  outsideScratch _ c.rightExtent c.scratchExtent c.scratchRight

private theorem Invocation.linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    32 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 554) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ hi))

private theorem resultByteHeld {base : Val} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected
      (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

def run (s : Cpu) := execute program s

attribute [local irreducible] run

private theorem Invocation.actualLeft {base : Val} (c : Invocation base) :
    SpanOutside ((execute argumentPermutation c.cpu).regs.get .rsi) (stackBase (execute argumentPermutation c.cpu)) := by
  obtain ⟨mem, sp, live, out, left, right⟩ := permutation_facts c.cpu c.live
  simpa only [left, stackBase, sp] using c.leftOutside

private theorem Invocation.actualRight {base : Val} (c : Invocation base) :
    SpanOutside ((execute argumentPermutation c.cpu).regs.get .rdx) (stackBase (execute argumentPermutation c.cpu)) := by
  obtain ⟨mem, sp, live, out, left, right⟩ := permutation_facts c.cpu c.live
  simpa only [right, stackBase, sp] using c.rightOutside

private theorem Invocation.actualReturn {base : Val} (c : Invocation base) :
    canonical ((execute argumentPermutation c.cpu).mem.readSize .q ((execute argumentPermutation c.cpu).regs.get .rsp)) = true := by
  obtain ⟨mem, sp, live, out, left, right⟩ := permutation_facts c.cpu c.live
  simpa only [mem, sp] using c.returnCanonical

private theorem Invocation.actualLink {base : Val} (c : Invocation base) : ∀ j : Fin 8,
    32 ≤ (((execute argumentPermutation c.cpu).regs.get .rsp + BitVec.ofNat 64 j.val -
      (execute argumentPermutation c.cpu).regs.get .rdi)).toNat := by
  obtain ⟨mem, sp, live, out, left, right⟩ := permutation_facts c.cpu c.live
  simpa only [sp, out] using c.linkOutside

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  exactBytes : (memoryWords out (resultAddr c.cpu)).bytes = reference (memoryWords c.cpu (leftAddr c.cpu)).bytes (memoryWords c.cpu (rightAddr c.cpu)).bytes
  rfcResidue : EthLib.Base.ByteOrder.ofLE (memoryWords out (resultAddr c.cpu)).bytes % rfcPrime = rfcProduct (memoryWords c.cpu (leftAddr c.cpu)).bytes (memoryWords c.cpu (rightAddr c.cpu)).bytes
  status : out.regs.get .rax = 0
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem scheduleSerial {base : Val} (c : Invocation base) (env : c.Environment)
    {serialState : Cpu} {events : List Event}
    (replay : Replay instructions base c.authority c.cpu program events serialState)
    (serial : serialState = execute program c.cpu)
    (owned : ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) :
    ∃ out, ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 157 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have code (i : Nat) (hi : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength instructions = 554 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := scheduled_owned replay env owned code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  have effect := serial_effect c.cpu c.live c.actualLeft c.actualRight c.actualReturn c.actualLink
  have exactOutput := output_exact c.cpu c.live c.actualLeft c.actualRight c.actualReturn c.actualLink
  rw [← serial] at effect exactOutput
  obtain ⟨memory, stack, status, ret, live⟩ := effect
  obtain ⟨bytes, residue, _⟩ := exactOutput
  obtain ⟨pMem,pSP,pLive,pOut,pLeft,pRight⟩ := permutation_facts c.cpu c.live
  have word (i : Fin 4) : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      serialState.mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    exact kept _ (resultByteHeld c i ⟨j, hj⟩)
  have reads : memoryWords {serialState with mem := mem} (resultAddr c.cpu) = memoryWords serialState (resultAddr c.cpu) := by
    have h0 := word 0; have h1 := word 1; have h2 := word 2; have h3 := word 3
    simp [memoryWords] at h0 h1 h2 h3 ⊢
    exact ⟨h0,h1,h2,h3⟩
  have frame := program_frame replay
  refine ⟨_, scheduled, by rw [replay.event_count]; decide +kernel, ?_, owned⟩
  refine ⟨?_, ?_, status, ?_, ?_, live, frame.1, frame.2, ?_⟩
  · rw [reads]; exact bytes
  · rw [reads]; exact residue
  · simpa only [pMem, pSP] using ret
  · simpa only [pSP] using stack
  · intro p held outside outsideStack
    refine (kept p held).trans ?_
    have cell : (byteView serialState.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory, writes_byteView, productStack, writes_byteView]
      simp only [pMem, stackBase, pSP, pOut]
      have outBound := caller_outside_delta _ c.resultExtent p outside
      have stackBound := caller_outside_delta _ c.scratchExtent p outsideStack
      change 72 ≤ (p - stackBase c.cpu).toNat at stackBound
      exact (writeWords_outside _ _ _ _ _ outBound).trans
        (writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide) stackBound))
    simpa only [byteView_read] using read8_of_cell p cell

noncomputable def clipped {base : Val} (c : Invocation base) : Crypto.Ed25519.FeMul.X86_64.Invocation base := by
  let sc := callScope base c.cpu
  let grants := Crypto.BlsFp6Mul.X86_64.restrict c.authority sc
  refine { cpu := c.cpu, authority := grants
           pc := c.pc
           code := c.code
           live := c.live
           stackAligned := c.stackAligned
           resultAligned := c.resultAligned
           leftAligned := c.leftAligned
           rightAligned := c.rightAligned
           returnCanonical := c.returnCanonical
           codeExtent := c.codeExtent
           linkExtent := c.linkExtent
           resultExtent := c.resultExtent
           leftExtent := c.leftExtent
           rightExtent := c.rightExtent
           scratchExtent := c.scratchExtent
           scratchCode := c.scratchCode
           scratchLink := c.scratchLink
           scratchLeft := c.scratchLeft
           scratchRight := c.scratchRight
           scratchOutput := c.scratchOutput
           separatesCode := c.separatesCode
           separatesLink := c.separatesLink
           separateLeft := c.separateLeft
           separateRight := c.separateRight
           codeAccess := ?_, linkAccess := ?_, leftAccess := ?_, rightAccess := ?_,
           scratchRead := ?_, scratchWrite := ?_, writable := ?_, permissions := Crypto.BlsFp6Mul.X86_64.restricted _ _
           executableReadOnly := ?_ }
  · intro p hp; exact ⟨(c.codeAccess p hp).1, (c.codeAccess p hp).2, Or.inl (Or.inl hp)⟩
  · intro p hp; exact ⟨(c.linkAccess p hp).1, (c.linkAccess p hp).2, Or.inl (Or.inr (Or.inl hp))⟩
  · intro p hp; exact ⟨(c.leftAccess p hp).1, (c.leftAccess p hp).2,
      Or.inl (Or.inr (Or.inr ⟨Or.inl hp, fun h => c.separateLeft p ⟨h, hp⟩⟩))⟩
  · intro p hp; exact ⟨(c.rightAccess p hp).1, (c.rightAccess p hp).2,
      Or.inl (Or.inr (Or.inr ⟨Or.inr hp, fun h => c.separateRight p ⟨h, hp⟩⟩))⟩
  · intro p hp; exact ⟨(c.scratchRead p hp).1, (c.scratchRead p hp).2, Or.inr (Or.inr hp)⟩
  · intro p hp; exact ⟨(c.scratchWrite p hp).1, (c.scratchWrite p hp).2, Or.inr hp⟩
  · intro p hp; exact ⟨(c.writable p hp).1, (c.writable p hp).2, Or.inl hp⟩
  · intro p executable writable; exact c.executableReadOnly p executable.1 writable.1

private theorem weaken {base : Val} {inner outer : Authority} {s t : Cpu} {ops events}
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    (path : Replay instructions base inner s ops events t) : Replay instructions base outer s ops events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih

set_option maxRecDepth 32768 in
private theorem scheduledMul {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu program events (run c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 157 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let small := clipped c
  obtain ⟨events, smallPath⟩ := native_trace c.cpu c.pc c.live c.code small.codeRights small.grants
    small.actualLeft small.actualRight small.actualReturn small.actualLink
  have owned : ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
    exact smallPath.borrowed_accesses small.permissions
  have path := weaken (Crypto.BlsFp6Mul.X86_64.restriction_subset c.authority (callScope base c.cpu)) smallPath
  obtain ⟨out, scheduled, bound, result, accesses⟩ := scheduleSerial c env path rfl owned
  exact ⟨out, events, by simpa only [run] using path, scheduled, bound, result, accesses⟩

private theorem observes {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (path : Replay instructions base authority s ops events t) :
    events = Crypto.X25519.Mul.X86_64.publicEvents ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ observed _ _ ih => simp [Crypto.X25519.Mul.X86_64.publicEvents, observed, ih]

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => callScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 157
  scheduled := fun {base} c env events out => ScheduledExecution instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := Crypto.X25519.Mul.X86_64.SamePublic a.cpu b.cpu

namespace ed25519_fe_mul

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 32768 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have trace := (observes runA).trans ((serial_public_ed same a.live b.live a.actualLeft a.actualRight b.actualLeft b.actualRight).trans (observes runB).symm)
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end ed25519_fe_mul
end Crypto.Ed25519.FeMul.X86_64.Standard
