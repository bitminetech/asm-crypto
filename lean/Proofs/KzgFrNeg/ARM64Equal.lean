import Proofs.KzgFrNeg.ARM64Replay
import Proofs.KzgFrNeg.ARM64Schedule
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.KzgFrNeg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)

def imageRegion (base : Address) : Region := ⟨base, 88⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x1
def inputAddr (s : Arm64.State) := s.readReg64 .x0
def fieldRegion (base : Address) : Region := ⟨base, 32⟩

def modulusRegion (base : Address) : Region :=
  ⟨base + BitVec.ofNat 64 arm64ModulusOffset, 32⟩

def negScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (modulusRegion base).Contains p ∨
    ((fieldRegion (inputAddr s)).Contains p ∧ ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (image base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofNat 64 arm64ModulusOffset) = modulusWords
  valid : (readWords cpu.mem (inputAddr cpu)).value < modulus
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  inputExtent : (fieldRegion (inputAddr cpu)).Valid
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedInput : (inputAddr cpu).toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readInput : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  inputDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (inputAddr cpu))

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (negScope base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 4) : i.val * 8 + 8 ≤ 32 := by
  have := i.isLt
  omega

private theorem Invocation.operands {base : Address} (c : Invocation base) : Operands c.cpu := by
  have table : constantAddr c.cpu = base + BitVec.ofNat 64 arm64ModulusOffset := by
    simp [constantAddr, c.pc]
  refine ⟨fun i => caller_region_read _ _ c.inputExtent c.readInput _ _ (nth_inside i), ?_, ?_,
    fun i => caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i)⟩
  · intro i
    rw [table]
    exact caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · rw [table]
    exact c.constantsMatch

private theorem resultByteHeld {base : Address} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (negScope base c.cpu).protected (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

def input (s : Arm64.State) : Words := readWords s.mem (inputAddr s)

def answer (s : Arm64.State) : Words := negateWords (input s)

structure NegResult {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readWords out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : Result (input c.cpu).bytes
    (readWords out.mem (resultAddr c.cpu)).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  status : out.readReg64 .x0 = 0
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (negScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def run (s : Arm64.State) := runDecoded program s

attribute [local irreducible] run

private structure SerialResult {base : Address} (c : Invocation base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  reference : Result (input c.cpu).bytes (answer c.cpu).bytes
  status : serialState.readReg64 .x0 = 0
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

private theorem native_path {base : Address} (c : Invocation base) :
    ∃ events, Replay (image base) c.cpu program events (run c.cpu) := by
  simpa only [run] using native_trace c.pc c.live c.code c.operands c.valid

private noncomputable def borrowedCPU {base : Address} (c : Invocation base) : Arm64.State :=
  {c.cpu with mem := restrictMem (negScope base c.cpu) c.cpu.mem}

private theorem borrowed_words {base : Address} (c : Invocation base) (p : Address) :
    readWords (borrowedCPU c).mem p = readWords c.cpu.mem p := by
  simp only [borrowedCPU, readWords, Crypto.X25519.Add.ARM64.readWords, restricted_read64]

private theorem borrowed_code {base : Address} (c : Invocation base) :
    (image base).CodeLoaded (borrowedCPU c).mem := by
  refine code_view c.code ?_
  intro i hi
  have n : (image base).code.length = 88 := by
    change (image 0).code.length = 88
    decide +kernel
  rw [n] at hi
  exact .inl (.inl (caller_region_contains_offset _ c.codeExtent i hi))

private noncomputable def borrowedCall {base : Address} (c : Invocation base) : Invocation base where
  cpu := borrowedCPU c
  pc := c.pc
  live := c.live
  code := borrowed_code c
  codeExtent := c.codeExtent
  constantsExtent := c.constantsExtent
  constantsMatch := (borrowed_words c _).trans c.constantsMatch
  valid := by rw [show inputAddr (borrowedCPU c) = inputAddr c.cpu from rfl, borrowed_words]; exact c.valid
  resultExtent := c.resultExtent
  inputExtent := c.inputExtent
  codeDisjoint := c.codeDisjoint
  constantsDisjoint := c.constantsDisjoint
  alignedResult := c.alignedResult
  alignedInput := c.alignedInput
  alignedStack := c.alignedStack
  alignedReturn := c.alignedReturn
  inputDisjoint := c.inputDisjoint
  readInput p hit := restrict_byte_read
    (.inl (.inr (.inr ⟨hit, fun both => c.inputDisjoint p ⟨both, hit⟩⟩))) (c.readInput p hit)
  readConstants p hit := restrict_byte_read (.inl (.inr (.inl hit))) (c.readConstants p hit)
  writeResult p hit := restrict_byte_write hit (c.writeResult p hit)

private theorem serial_result {base : Address} (c : Invocation base) :
    SerialResult c (run c.cpu) := by
  obtain ⟨memory, ret, stack, running, reference, status⟩ := serial c.cpu c.operands c.valid
  unfold run
  exact ⟨memory, ret, stack, running, reference, status, frame c.cpu⟩

private theorem result_word {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (cells : SameCellsOn (negScope base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) (i : Fin 4) :
    out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) = nthWord (answer c.cpu) i.val := by
  have agree : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
    read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c i j)).symm)
  rw [agree, memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]

private theorem result_words {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (cells : SameCellsOn (negScope base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) :
    readWords out.mem (resultAddr c.cpu) = answer c.cpu := by
  have word := result_word c cells memory
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
  cases w
  simp [readWords, Crypto.X25519.Add.ARM64.readWords, nthWord] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

private theorem transport_result {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (facts : SerialResult c serialState) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (negScope base c.cpu).protected serialState.mem out.mem) : NegResult c out := by
  obtain ⟨memory, ret, stack, running, reference, status, regsSaved⟩ := facts
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact reference, (congrArg Arm64.State.pc states).symm.trans ret,
    (by simpa only [projection_read64] using
      (congrArg (fun s : Arm64.State => s.readReg64 .x0) states).symm.trans status),
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live), ?_, ?_⟩
  · refine ⟨?_, (congrArg Arm64.State.sp states).symm.trans stack,
      (congrArg Arm64.State.vregs states).symm.trans regsSaved.vectors,
      (congrArg Arm64.State.fpsr states).symm.trans regsSaved.fpsr,
      (congrArg Arm64.State.tpidrEl0 states).symm.trans regsSaved.threadPointer⟩
    funext i
    have agree (r : Arm64.Reg) : out.readReg64 r = serialState.readReg64 r := by
      simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) states).symm
    unfold nonvolatile
    exact (agree _).trans (regsSaved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside
    exact (cells p held).symm.trans (by
      rw [memory, writeWords]
      apply writeWords_outside
      exact caller_outside_delta _ c.resultExtent p outside)

private theorem straight_line : program.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted image_decodes

private theorem steps_bound {base : Address} {s serialState : Arm64.State}
    {events : List InstructionObservation}
    (path : Replay (image base) s program events serialState) : events.length ≤ 22 := by
  rw [path.event_count]
  decide +kernel

private theorem schedule_from_replay {base : Address} (c : Invocation base) (env : c.Environment)
    {serialState : Arm64.State} {events : List InstructionObservation}
    (path : Replay (image base) c.cpu program events serialState)
    (facts : SerialResult c serialState) :
    ∃ out, ScheduledExecution (image base) env 0 c.cpu events out ∧ NegResult c out ∧
      ∀ e ∈ events, CallAccess (negScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨viewEvents, view⟩ := native_path (borrowedCall c)
  have same : PublicRegisters (publicArgs false) c.cpu (borrowedCPU c) :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  have eq : events = viewEvents := public_trace path view same
  have owned : ∀ e ∈ events, CallAccess (negScope base c.cpu) (observedAccessEvent e) := by
    rw [eq]
    have scope := restricted_scope (negScope base c.cpu) c.cpu.mem
    exact view.borrowed_accesses straight_line ⟨scope.read, scope.exec, scope.write⟩
  obtain ⟨out, scheduled, states, cells⟩ :=
    scheduleOwned path straight_line env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, scheduled, transport_result c facts states cells, owned⟩

private theorem scheduledNeg {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu program events (run c.cpu) ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 22 ∧ NegResult c out ∧
      ∀ e ∈ events, CallAccess (negScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path c
  obtain ⟨out, scheduled, result, accesses⟩ := schedule_from_replay c env path (serial_result c)
  exact ⟨out, events, path, scheduled, steps_bound path, result, accesses⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => negScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := NegResult
  stepBound := fun _ => 22
  scheduled := fun {base} c env events out => ScheduledExecution (image base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution (image base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (publicArgs false) a.cpu b.cpu

namespace kzg_fr_neg

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledNeg call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledNeg a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledNeg b envB
    have observed := public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal
end kzg_fr_neg
end Crypto.KzgFrNeg.ARM64
