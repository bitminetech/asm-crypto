import Proofs.BlsFp6Mul.X86Authority
import Proofs.BlsFpAdd.X86StandardEntryPath
import Proofs.BlsFpAdd.EthLibAdapter
import Proofs.X25519Add.X86Rules
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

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

def entryResultAddr (s : Cpu) := s.regs.get .rdx
def entryInputAddr (s : Cpu) := s.regs.get .rdi
def entryRightAddr (s : Cpu) := s.regs.get .rsi

def codeRegion (base : Val) : Region := ⟨base, 185⟩
def stackRegion (s : Cpu) : Region := ⟨stackAddr s, 8⟩
def fieldRegion (base : Val) : Region := ⟨base, 48⟩
def constantRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩
def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := ((codeRegion base).Contains p ∨ (stackRegion s).Contains p ∨ (constantRegion base).Contains p) ∨
    (((fieldRegion (entryInputAddr s)).Contains p ∨ (fieldRegion (entryRightAddr s)).Contains p) ∧
      ¬(fieldRegion (entryResultAddr s)).Contains p)
  exclusive p := (fieldRegion (entryResultAddr s)).Contains p

structure Invocation (base : Val) where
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
  permissions : ScopedAuthority (callScope base cpu) authority
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.grants {base : Val} (c : Invocation base) : EntryGrants base c.authority c.cpu := by
  have size : byteLength x86Instructions = 185 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun i hi => c.rightAccess _ (caller_region_contains_offset _ c.rightExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.readableResult _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem Invocation.linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    48 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - entryResultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem Invocation.boundary {base : Val} (c : Invocation base) :
    Boundary (execute entryMoves c.cpu) := by
  obtain ⟨dst, left, right, stack, mem, _, pc⟩ := prefix_effect c.cpu c.live
  have addr : constantAddr (execute entryMoves c.cpu) = (constantRegion base).base := by
    simp [constantAddr, constantRegion, pc, c.pc, x86ModulusOffset,
      Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [memoryWords, mem, left, entryInputAddr] using c.leftValid
  · simpa only [memoryWords, mem, right, entryRightAddr] using c.rightValid
  · rw [addr]
    simpa only [memoryWords, mem] using c.constantMatch
  · intro j
    rw [addr, dst]
    let p := (constantRegion base).base + BitVec.ofNat 64 j.val
    have inTable : (constantRegion base).Contains p :=
      caller_region_contains_offset _ c.constantExtent _ j.isLt
    exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesConstant p ⟨hit, inTable⟩)
  · intro j
    rw [stack, dst]
    exact c.linkOutside j
  · rw [mem, stack]
    exact c.returnCanonical

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 185) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ hi)))

private theorem resultByteHeld {base : Val} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (callScope base c.cpu).protected
      (entryResultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

def leftInput (s : Cpu) := memoryWords s (entryInputAddr s)
def rightInput (s : Cpu) := memoryWords s (entryRightAddr s)
def answer (s : Cpu) := addResidues (leftInput s) (rightInput s)

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

theorem program_end (s : Cpu) : execute program s = step returnInstr (step zeroStatus (execute body s)) := by
  have shape : program = body ++ [zeroStatus, returnInstr] := by simp [program, body, code, List.append_assoc]
  rw [shape]
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

def run (s : Cpu) := execute fullCode s

attribute [local irreducible] run

private theorem return_preserves (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]

set_option maxRecDepth 8192 in
private theorem prefix_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute entryMoves s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  change (execute [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s).regs.get (savedReg i) = _
  fin_cases i <;>
    simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.step_mov,
      live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView, Crypto.X86_64.savedReg, Regs.get_set_ne]

private theorem zero_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (step zeroStatus s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  fin_cases i <;>
    simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Crypto.X86_64.savedReg, Regs.get_set_ne]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem nativeEffect {base : Val} (c : Invocation base) :
    byteView (run c.cpu).mem = writeWords
      (writeWords (byteView c.cpu.mem) (entryResultAddr c.cpu) (addLimbs (leftInput c.cpu) (rightInput c.cpu)).1)
      (entryResultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
      (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
      (run c.cpu).regs.get .rax = 0#64 ∧
      (∀ i : Fin 6, (run c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      (answer c.cpu).value = ethlibReference (leftInput c.cpu).bytes (rightInput c.cpu).bytes := by
  obtain ⟨written, live, pc, sp, status⟩ := entry_serial c.cpu c.live c.boundary
  unfold run
  refine ⟨written, pc, sp, live, status, ?_, residues_ethlib _ _ c.leftValid c.rightValid⟩
  intro i
  let mid := execute entryMoves c.cpu
  have midLive : mid.ms = none := (prefix_effect c.cpu c.live).2.2.2.2.2.1
  have bodyRunning (ops : List Instr) (s : Cpu) (running : s.ms = none)
      (within : ∀ i ∈ ops, i ∈ body) : (execute ops s).ms = none := by
    induction ops generalizing s with
    | nil => exact running
    | cons i rest ih =>
      exact ih _ (body_context i (within _ (by simp)) s running).1
        (fun i hi => within i (List.mem_cons_of_mem _ hi))
  have bodyLive : (execute body mid).ms = none := bodyRunning body mid midLive (fun _ h => h)
  unfold fullCode
  simp only [execute, List.foldl_append]
  change (execute code mid).regs.get (savedReg i) = _
  rw [program_end]
  exact (return_preserves _ _ (by revert i; decide +kernel)).trans
    ((zero_saved _ bodyLive i).trans
      ((body_frame body mid midLive (fun _ h => h) _ (by revert i; decide +kernel)).trans
        (prefix_saved c.cpu c.live i)))

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  words : memoryWords out (entryResultAddr c.cpu) = answer c.cpu
  fieldValue : (memoryWords out (entryResultAddr c.cpu)).value =
    ethlibReference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (entryResultAddr c.cpu)).Contains p →
    out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 8192 in
private theorem scheduleCall {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay x86Instructions base c.authority c.cpu fullCode events (run c.cpu) ∧
      ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ fullCode.length ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machinePath⟩ := entry_path c.pc c.code c.live ⟨c.grants.code, c.executableReadOnly⟩ c.grants
  have replay : Replay x86Instructions base c.authority c.cpu fullCode events (run c.cpu) := by
    simpa only [run] using machinePath
  have frame := Crypto.BlsFpAdd.X86_64.Standard.Replay.keeps_platform replay
  have effect := nativeEffect c
  generalize run c.cpu = serialState at replay effect frame ⊢
  have code (i : Nat) (hi : i < byteLength x86Instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength x86Instructions = 185 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env c.permissions code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, ret, stack, live, status, regs, reference⟩ := effect
  have word (i : Fin 6) : mem.readSize .q (entryResultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have agree : mem.readSize .q (entryResultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.readSize .q (entryResultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (resultByteHeld c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have reads : memoryWords {serialState with mem := mem} (entryResultAddr c.cpu) = answer c.cpu := by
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
    ⟨reads, by rw [reads]; exact reference, status, ret, stack, live, ?_, frame, ?_⟩,
    replay.borrowed_accesses c.permissions⟩
  · intro i
    exact regs i
  · intro p held outside
    refine (kept p held).trans ?_
    have cell : (byteView serialState.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory]
      have away := caller_outside_delta _ c.resultExtent p outside
      exact (writeWords_outside _ _ _ 6 _ away).trans (writeWords_outside _ _ _ 6 _ away)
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
  stepBound := fun _ => fullCode.length
  scheduled := fun {base} c env events out => ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := EntryPublic a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (stackAddr a.cpu) = b.cpu.mem.readSize .q (stackAddr b.cpu)

namespace bls_fp_add_standard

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
    have trace := entry_public runA runB a.live b.live same.1 a.pc
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end bls_fp_add_standard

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
