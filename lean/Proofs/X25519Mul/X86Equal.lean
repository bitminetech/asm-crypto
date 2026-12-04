import Proofs.X25519Mul.X86Frame
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.X25519.Mul.X86_64

open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)
open Crypto.X25519.Add.X86_64 (memoryWords storeWords)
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

def resultAddr (s : Cpu) := s.regs.get .rdi
def leftAddr (s : Cpu) := s.regs.get .rsi
def rightAddr (s : Cpu) := s.regs.get .rdx
def stackAddr (s : Cpu) := s.regs.get .rsp

def codeRegion (base : Val) : Region := ⟨base, 540⟩
def stackRegion (s : Cpu) : Region := ⟨stackAddr s, 8⟩
def scratchRegion (s : Cpu) : Region := ⟨stackBase s, 72⟩
def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (stackRegion s).Contains p ∨
    (((fieldRegion (leftAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p ∨ (scratchRegion s).Contains p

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
  permissions : ScopedAuthority (callScope base cpu) authority
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.codeRights {base : Val} (c : Invocation base) :
    CodeAuthority instructions base c.authority := by
  have size : byteLength instructions = 540 := by decide +kernel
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

private theorem Invocation.grants {base : Val} (c : Invocation base) : Grants c.authority c.cpu := by
  refine ⟨⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    exact region_bytes _ c.leftExtent false c.leftAccess _ (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · intro i
    exact region_bytes _ c.rightExtent false c.rightAccess _ (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · intro i
    exact region_bytes _ c.scratchExtent false c.scratchRead _ (by change i.val * 8 + 8 ≤ 72; have := i.isLt; omega)
  · intro i
    exact region_bytes _ c.scratchExtent true c.scratchWrite _ (by change i.val * 8 + 8 ≤ 72; have := i.isLt; omega)
  · intro i
    exact region_bytes _ c.resultExtent true c.writable _ (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · rintro p ⟨i, inside, rfl⟩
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

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 540) :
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

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  words : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : RepresentsProduct (inputA c.cpu).bytes (inputB c.cpu).bytes (memoryWords out (resultAddr c.cpu)).bytes
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 16384 in
private theorem scheduleSerial {base : Val} (c : Invocation base) (env : c.Environment)
    {serialState : Cpu} {events : List Event}
    (replay : Replay instructions base c.authority c.cpu program events serialState)
    (frame : (∀ r : Fin 6, serialState.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)) ∧
      platformState serialState = platformState c.cpu)
    (effect : SerialResult c.cpu serialState) :
    ∃ out, ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 152 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have code (i : Nat) (hi : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength instructions = 540 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env c.permissions code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, stack, ret, live⟩ := effect
  have word (i : Fin 4) : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have agree : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (resultByteHeld c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have reads : memoryWords {serialState with mem := mem} (resultAddr c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨_, scheduled, by rw [replay.event_count]; decide +kernel,
    ⟨reads, by rw [reads]; exact answer_reference c.cpu, ret, stack, live, frame.1, frame.2, ?_⟩,
    replay.borrowed_accesses c.permissions⟩
  · intro p held outside outsideStack
    refine (kept p held).trans ?_
    have cell : (byteView serialState.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory, writes_byteView, productStack, writes_byteView]
      have outBound := caller_outside_delta _ c.resultExtent p outside
      have stackBound := caller_outside_delta _ c.scratchExtent p outsideStack
      change 72 ≤ (p - stackBase c.cpu).toNat at stackBound
      exact (writeWords_outside _ _ _ _ _ outBound).trans
        (writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide) stackBound))
    simpa only [byteView_read] using read8_of_cell p cell

set_option maxRecDepth 16384 in
private theorem scheduledMul {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu program events (run c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 152 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machinePath⟩ := native_trace c.cpu c.pc c.live c.code c.codeRights c.grants
    c.leftOutside c.rightOutside c.returnCanonical c.linkOutside
  have replay : Replay instructions base c.authority c.cpu program events (run c.cpu) := by
    simpa only [run] using machinePath
  have fact : SerialResult c.cpu (run c.cpu) := by
    simpa only [run] using serial_effect c.cpu c.live c.leftOutside c.rightOutside c.returnCanonical c.linkOutside
  obtain ⟨out, scheduled, bound, result, accesses⟩ :=
    scheduleSerial c env replay (program_frame replay) fact
  exact ⟨out, events, replay, scheduled, bound, result, accesses⟩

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
  stepBound := fun _ => 152
  scheduled := fun {base} c env events out => ScheduledExecution instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace x25519_mul

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16384 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have trace := public_trace runA runB same a.live b.live a.leftOutside a.rightOutside b.leftOutside b.rightOutside
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end x25519_mul

end Crypto.X25519.Mul.X86_64
