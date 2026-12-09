import Proofs.BlsFpNeg.X86StandardEntryPath
import Proofs.BlsFpNeg.X86StandardStatus
import Proofs.X25519Add.X86Rules
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.BlsFpNeg.X86_64.Standard.ActualRules

open X86 Crypto.Baseline Crypto.BlsFpNeg Crypto.BlsFpNeg.X86_64.Standard
open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Val) : Region := ⟨base, 147⟩
def argInput (s : Cpu) := s.regs.get .rdi
def argResult (s : Cpu) := s.regs.get .rsi
def stackRegion (s : Cpu) : Region := ⟨stackAddr s, 8⟩
def fieldRegion (base : Val) : Region := ⟨base, 48⟩
def constantRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, 48⟩
def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := ((codeRegion base).Contains p ∨ (stackRegion s).Contains p ∨ (constantRegion base).Contains p) ∨
    ((fieldRegion (argInput s)).Contains p ∧ ¬(fieldRegion (argResult s)).Contains p)
  exclusive p := (fieldRegion (argResult s)).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded imageInstructions base cpu
  live : cpu.ms = none
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (argResult cpu).toNat % 8 = 0
  inputAligned : (argInput cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : memoryWords cpu (base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords
  valid : (memoryWords cpu (argInput cpu)).value < modulus
  linkExtent : (stackRegion cpu).Valid
  resultExtent : (fieldRegion (argResult cpu)).Valid
  inputExtent : (fieldRegion (argInput cpu)).Valid
  separatesInput : (fieldRegion (argResult cpu)).Disjoint (fieldRegion (argInput cpu))
  separatesCode : (fieldRegion (argResult cpu)).Disjoint (codeRegion base)
  separatesConstant : (fieldRegion (argResult cpu)).Disjoint (constantRegion base)
  separatesLink : (fieldRegion (argResult cpu)).Disjoint (stackRegion cpu)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  constantAccess : ∀ p, (constantRegion base).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  inputAccess : ∀ p, (fieldRegion (argInput cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (argResult cpu)).Contains p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (callScope base cpu) authority
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.grants {base : Val} (c : Invocation base) : EntryGrants base c.authority c.cpu := by
  have size : byteLength imageInstructions = 147 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem Invocation.linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    48 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - argResult c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 147) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ hi)))

private theorem resultByteHeld {base : Val} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (callScope base c.cpu).protected
      (argResult c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

def input (s : Cpu) := memoryWords s (argInput s)
def answer (s : Cpu) := negateWords (input s)

def run (s : Cpu) := execute fullCode s

attribute [local irreducible] run

set_option maxRecDepth 8192 in
private theorem nativeEffect {base : Val} (c : Invocation base) :
    byteView (run c.cpu).mem = writeWords (byteView c.cpu.mem) (argResult c.cpu) (answer c.cpu) ∧
      (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
      (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
      (run c.cpu).regs.get .rax = 0#64 ∧
      (∀ i : Fin 6, (run c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      (answer c.cpu).value = ethlibReference (input c.cpu).bytes := by
  let s := c.cpu
  have constant : memoryWords s (s.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords := by
    rw [c.pc]; exact c.constantMatch
  have apart (i : Fin 8) : 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rsi).toNat := c.linkOutside i
  have serial := entry_serial s c.live constant c.valid c.returnCanonical apart
  obtain ⟨memory, live, ret, stack, status, reference⟩ := serial
  let mid := execute entryMoves s
  let written := execute body mid
  let cleared := step zeroStatus written
  obtain ⟨_, _, prefixSp, _, prefixLive, _⟩ := prefix_effect s c.live
  have bodySp : written.regs.get .rsp = s.regs.get .rsp :=
    (body_frame body mid prefixLive (fun _ h => h) .rsp (by simp [clobbers])).trans prefixSp
  obtain ⟨_, running, _⟩ := entry_body_serial s c.live constant c.valid
  obtain ⟨clearLive, _, clearMem, clearRegs⟩ := clear_step written (by simpa [written, mid] using running)
  have clearSp : cleared.regs.get .rsp = s.regs.get .rsp := by
    change (step zeroStatus written).regs.get .rsp = _
    rw [clearRegs, Regs.get_set_ne]
    exact bodySp
    decide
  have bodyMemory : byteView written.mem = writeWords (byteView s.mem) (s.regs.get .rsi)
      (negateWords (memoryWords s (s.regs.get .rdi))) := (entry_body_ethlib s c.live constant c.valid).1
  have clearLink : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearSp, show cleared.mem = written.mem from clearMem, byteView_read64, byteView_read64, bodyMemory, writeWords]
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (apart i))
  have ready : cleared.stopped = false := by simp [Cpu.stopped, show cleared.ms = none from clearLive]
  have retEffect := return_effect cleared ready (by rw [clearLink]; exact c.returnCanonical)
  have execution : execute fullCode s = step returnInstr cleared := by
    simp only [fullCode, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, cleared, written, mid]
  have preserved (i : Fin 6) : (execute fullCode s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have hrax : savedReg i ≠ .rax := by revert i; decide +kernel
    have hrdi : savedReg i ≠ .rdi := by revert i; decide +kernel
    have hrsi : savedReg i ≠ .rsi := by revert i; decide +kernel
    have hrsp : savedReg i ≠ .rsp := by revert i; decide +kernel
    have hclobbers : savedReg i ∉ clobbers := by revert i; decide +kernel
    rw [execution, retEffect, Regs.get_set_ne _ _ _ _ (Ne.symm hrsp)]
    change cleared.regs.get (savedReg i) = _
    rw [show cleared.regs = written.regs.set .rax 0 from clearRegs, Regs.get_set_ne _ _ _ _ (Ne.symm hrax)]
    exact (body_frame body mid prefixLive (fun _ h => h) _ hclobbers).trans
      (prefix_preserves s c.live _ hrax hrdi hrsi)
  unfold run
  exact ⟨memory, ret, stack, live, status, preserved, reference⟩

structure NegResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  words : memoryWords out (argResult c.cpu) = answer c.cpu
  fieldValue : (memoryWords out (argResult c.cpu)).value = ethlibReference (input c.cpu).bytes
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (argResult c.cpu)).Contains p →
    out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 8192 in
private theorem scheduledNeg {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay imageInstructions base c.authority c.cpu fullCode events (run c.cpu) ∧
      ScheduledExecution imageInstructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 37 ∧ NegResult c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machinePath⟩ := entry_path c.pc c.code c.live c.grants c.executableReadOnly
  have replay : Replay imageInstructions base c.authority c.cpu fullCode events (run c.cpu) := by
    simpa only [run] using machinePath
  have frame := replay.keeps_platform
  have effect := nativeEffect c
  generalize run c.cpu = serialState at replay effect frame ⊢
  have code (i : Nat) (hi : i < byteLength imageInstructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength imageInstructions = 147 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env c.permissions code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, ret, stack, live, status, regs, reference⟩ := effect
  have word (i : Fin 6) : mem.readSize .q (argResult c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have agree : mem.readSize .q (argResult c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.readSize .q (argResult c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (resultByteHeld c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have reads : memoryWords {serialState with mem := mem} (argResult c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    have h4 := word 4
    have h5 := word 5
    generalize answer c.cpu = w at h0 h1 h2 h3 h4 h5 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  refine ⟨_, events, replay, scheduled, by rw [replay.event_count]; decide +kernel,
    ⟨reads, by rw [reads]; exact reference, status, ret, stack, live, regs, frame, ?_⟩,
    replay.borrowed_accesses c.permissions⟩
  · intro p held outside
    refine (kept p held).trans ?_
    have cell : (byteView serialState.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory, writeWords]
      exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent p outside)
    simpa only [byteView_read] using read8_of_cell p cell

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
  result := NegResult
  stepBound := fun _ => 37
  scheduled := fun {base} c env events out => ScheduledExecution imageInstructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution imageInstructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := EntryPublic a.cpu b.cpu

namespace bls_fp_neg

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledNeg call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledNeg a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledNeg b envB
    have trace := entry_public runA runB a.live b.live same a.pc
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end bls_fp_neg
end Crypto.BlsFpNeg.X86_64.Standard.ActualRules
