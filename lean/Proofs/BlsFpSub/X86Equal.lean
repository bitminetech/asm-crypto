import Proofs.BlsFpSub.X86Path
import Proofs.BlsFpSub.X86Serial
import Proofs.X25519Add.X86Rules
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.BlsFpSub.X86_64

set_option maxRecDepth 8192

open X86 Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords nthWord writeWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Val) : Region := ⟨base, 181⟩
def stackRegion (s : Cpu) : Region := ⟨stackAddr s, 8⟩
def fieldRegion (base : Val) : Region := ⟨base, 48⟩
def constantRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86ModulusOffset, 48⟩
def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := ((codeRegion base).Contains p ∨ (stackRegion s).Contains p ∨ (constantRegion base).Contains p) ∨
    (((fieldRegion (inputAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded x86Instructions base cpu
  live : cpu.ms = none
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  inputAligned : (inputAddr cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : memoryWords cpu (base + BitVec.ofNat 64 x86ModulusOffset) = modulusWords
  leftValid : (memoryWords cpu (inputAddr cpu)).value < modulus
  rightValid : (memoryWords cpu (rightAddr cpu)).value < modulus
  linkExtent : (stackRegion cpu).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  inputExtent : (fieldRegion (inputAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  separatesCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separatesConstant : (fieldRegion (resultAddr cpu)).Disjoint (constantRegion base)
  separatesLink : (fieldRegion (resultAddr cpu)).Disjoint (stackRegion cpu)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  constantAccess : ∀ p, (constantRegion base).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  inputAccess : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  rightAccess : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (callScope base cpu) authority
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.grants {base : Val} (c : Invocation base) : Grants base c.authority 0 c.cpu := by
  have size : byteLength x86Instructions = 181 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun _ i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun _ i hi => c.rightAccess _ (caller_region_contains_offset _ c.rightExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem Invocation.linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    48 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem Invocation.poolOutside {base : Val} (c : Invocation base) : PoolOutside c.cpu := by
  intro i j
  have delta : 8 * i.val + j.val < 48 := by
    have := i.isLt
    have := j.isLt
    omega
  rw [modulusAddress, c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := (base + BitVec.ofNat 64 x86ModulusOffset) + BitVec.ofNat 64 (8 * i.val + j.val)
  have inTable : (constantRegion base).Contains p :=
    caller_region_contains_offset _ c.constantExtent _ delta
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesConstant p ⟨hit, inTable⟩)

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 181) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ hi)))

private theorem resultByteHeld {base : Val} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (callScope base c.cpu).protected
      (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

def leftInput (s : Cpu) := memoryWords s (inputAddr s)
def rightInput (s : Cpu) := memoryWords s (rightAddr s)
def answer (s : Cpu) := subtractResidues (leftInput s) (rightInput s)

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

theorem program_end (s : Cpu) : execute program s = step returnInstr (execute body s) := by
  have shape : program = body ++ [returnInstr] := by simp [program, body, List.append_assoc]
  rw [shape]
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

def run (s : Cpu) := execute program s

attribute [local irreducible] run

set_option maxRecDepth 8192 in
private theorem nativeEffect {base : Val} (c : Invocation base) :
    byteView (run c.cpu).mem = writeWords (byteView c.cpu.mem) (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
      (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
      (∀ r, r ∉ clobbers → r ≠ .rsp → (run c.cpu).regs.get r = c.cpu.regs.get r) ∧
      (answer c.cpu).value = reference (leftInput c.cpu).bytes (rightInput c.cpu).bytes := by
  let s := c.cpu
  let before := execute body s
  have kept (r : GPR) (h : r ∉ clobbers) : before.regs.get r = s.regs.get r :=
    body_frame body s c.live (fun _ h => h) r h
  have constants : memoryWords s (modulusAddress s.rip) = modulusWords := by
    rw [show s.rip = base from c.pc]
    exact c.constantMatch
  obtain ⟨memory, running⟩ := body_serial s c.live constants c.poolOutside
  have fieldResult := residues_reference (leftInput s) (rightInput s) c.leftValid c.rightValid
  change byteView before.mem = writeWords (byteView s.mem) (resultAddr s) (answer s) at memory
  have sp : before.regs.get .rsp = stackAddr s := kept _ (by simp [clobbers, GPR.noConfusion])
  have pureReturn : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (stackAddr s) := by
    rw [sp, byteView_read64, byteView_read64, memory, writeWords]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (c.linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  unfold run
  rw [program_end s, return_effect before ready (by rw [pureReturn]; exact c.returnCanonical)]
  refine ⟨memory, pureReturn, ?_, running, ?_, fieldResult⟩
  · rw [Regs.get_set_same, sp]
  · intro r keep away
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm away)]
    exact kept r keep

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  words : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : (memoryWords out (resultAddr c.cpu)).value =
    reference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 8192 in
private theorem scheduleCall {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay x86Instructions base c.authority c.cpu program events (run c.cpu) ∧
      ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ program.length ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machinePath⟩ := path c.pc c.code c.live c.grants c.executableReadOnly
  have replay : Replay x86Instructions base c.authority c.cpu program events (run c.cpu) := by
    simpa only [run] using machinePath
  have frame := replay.keeps_platform
  have effect := nativeEffect c
  generalize run c.cpu = serialState at replay effect frame ⊢
  have code (i : Nat) (hi : i < byteLength x86Instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength x86Instructions = 181 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env c.permissions code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, ret, stack, live, regs, reference⟩ := effect
  have word (i : Fin 6) : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have agree : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (resultByteHeld c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have reads : memoryWords {serialState with mem := mem} (resultAddr c.cpu) = answer c.cpu := by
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
  refine ⟨_, events, replay, scheduled, by rw [replay.event_count],
    ⟨reads, by rw [reads]; exact reference, ret, stack, live, ?_, frame, ?_⟩,
    replay.borrowed_accesses c.permissions⟩
  · intro i
    exact regs _ (by revert i; decide +kernel) (by revert i; decide +kernel)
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
  result := Result
  stepBound := fun _ => program.length
  scheduled := fun {base} c env events out => ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SameAddress a.cpu b.cpu 0 ∧
    a.cpu.mem.readSize .q (stackAddr a.cpu) = b.cpu.mem.readSize .q (stackAddr b.cpu)

namespace bls_fp_sub

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduleCall call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduleCall a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduleCall b envB
    have trace := public_trace runA runB same.1 a.pc
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end bls_fp_sub
end Crypto.BlsFpSub.X86_64
