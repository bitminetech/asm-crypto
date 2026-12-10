import Proofs.BlsFpNeg.ARM64StandardEqual
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpNeg.ARM64.Standard.Actual.Ambient

open Crypto.Baseline Crypto.ARM64.Imported Crypto.BlsFpNeg
open Crypto.BlsFpNeg.ARM64.Standard.Actual (image fullCode native_trace entry_serial frame public_trace)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64.Standard (entryMoves prefix_effect arm64ModulusOffset)
open Crypto.BlsFpNeg.ARM64.StandardTrace (publicArgsFor)
open Crypto.X25519.Add (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved)

def imageRegion (base : Address) : Region := ⟨base, 136⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x1
def inputAddr (s : Arm64.State) := s.readReg64 .x0
def fieldRegion (base : Address) : Region := ⟨base, 48⟩

def modulusRegion (base : Address) : Region :=
  ⟨base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset, 48⟩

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
  constantsMatch : readWords cpu.mem (base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset) = modulusWords
  valid : (readWords cpu.mem (inputAddr cpu)).value < modulus
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  inputExtent : (fieldRegion (inputAddr cpu)).Valid
  inputDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (inputAddr cpu))
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedInput : (inputAddr cpu).toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readInput : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (negScope base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
  have := i.isLt
  omega

private theorem Invocation.operands {base : Address} (c : Invocation base) :
    Operands (runDecoded entryMoves c.cpu) := by
  obtain ⟨r0, r1, lr, mem, sp, live, pc⟩ := prefix_effect c.cpu
  have table : constantAddr (runDecoded entryMoves c.cpu) =
      base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset := by
    simp [constantAddr, arm64ModulusOffset, pc, c.pc,
      Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mem, r1, inputAddr] using
      (fun i => caller_region_read _ _ c.inputExtent c.readInput _ _ (nth_inside i))
  · rw [mem, table]
    exact fun i => caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · simpa [mem, table] using c.constantsMatch
  · simpa [mem, r0, resultAddr] using
      (fun i => caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i))

noncomputable def clipped {base : Address} (c : Invocation base) : Invocation base := by
  let sc := negScope base c.cpu
  refine { cpu := view sc c.cpu
           pc := by simpa using c.pc
           live := by simpa using c.live
           codeExtent := c.codeExtent
           constantsExtent := c.constantsExtent
           constantsMatch := ?_, valid := ?_
           resultExtent := by simpa [resultAddr] using c.resultExtent
           inputExtent := by simpa [inputAddr] using c.inputExtent
           inputDisjoint := by simpa [resultAddr, inputAddr] using c.inputDisjoint
           codeDisjoint := by simpa [resultAddr] using c.codeDisjoint
           constantsDisjoint := by simpa [resultAddr] using c.constantsDisjoint
           alignedResult := by simpa [resultAddr] using c.alignedResult
           alignedInput := by simpa [inputAddr] using c.alignedInput
           alignedStack := by simpa [Arm64.State.spAligned] using c.alignedStack
           alignedReturn := by simpa using c.alignedReturn
           code := ?_, readInput := ?_, readConstants := ?_, writeResult := ?_ }
  · rw [view_mem]
    apply code_view c.code
    intro i hi
    apply Or.inl; apply Or.inl
    apply caller_region_contains_offset _ c.codeExtent
    have length : (image base).code.length = 136 := by change (image 0).code.length = 136; decide +kernel
    simpa [image, Crypto.Poly1305.ARM64.routineImage] using (show i < 136 by omega)
  · simpa [readWords, restricted_read64] using c.constantsMatch
  · simpa [readWords, inputAddr, restricted_read64] using c.valid
  · intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.readInput p (by simpa [inputAddr] using hp))
    exact Or.inl (Or.inr (Or.inr ⟨by simpa [inputAddr] using hp,
      fun h => c.inputDisjoint p ⟨h, by simpa [inputAddr] using hp⟩⟩))
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (Or.inl (Or.inr (Or.inl hp))) (c.readConstants p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (by simpa [resultAddr] using hp) (c.writeResult p (by simpa [resultAddr] using hp))

private theorem resultByteHeld {base : Address} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (negScope base c.cpu).protected (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

def input (s : Arm64.State) : Words := readWords s.mem (inputAddr s)

def answer (s : Arm64.State) : Words := negateWords (input s)

structure NegResult {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readWords out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readWords out.mem (resultAddr c.cpu)).value = ethlibReference (input c.cpu).bytes
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (negScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def run (s : Arm64.State) := runDecoded fullCode s

attribute [local irreducible] run

private structure SerialResult {base : Address} (c : Invocation base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  reference : (answer c.cpu).value = ethlibReference (input c.cpu).bytes
  status : serialState.readReg64 .x0 = 0#64
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

private theorem native_path {base : Address} (c : Invocation base) :
    ∃ events, Replay (image base) c.cpu fullCode events (run c.cpu) := by
  simpa only [run] using native_trace c.pc c.live c.code c.operands c.valid

private theorem serial_result {base : Address} (c : Invocation base) :
    SerialResult c (run c.cpu) := by
  obtain ⟨memory, ret, stack, running, status, reference⟩ := entry_serial c.cpu c.operands c.valid
  unfold run
  exact ⟨memory, ret, stack, running, reference, status, frame c.cpu⟩

private theorem result_word {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (cells : SameCellsOn (negScope base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) (i : Fin 6) :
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
  have h4 := word 4
  have h5 := word 5
  generalize answer c.cpu = w at h0 h1 h2 h3 h4 h5 ⊢
  cases w
  simp [readWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem transport_result {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (facts : SerialResult c serialState) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (negScope base c.cpu).protected serialState.mem out.mem) : NegResult c out := by
  obtain ⟨memory, ret, stack, running, reference, status, regsSaved⟩ := facts
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact reference, ?_, (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live), ?_, ?_⟩
  · exact (by simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 .x0) states).symm.trans status)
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

private theorem straight_line : fullCode.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted image_decodes

private theorem steps_bound {base : Address} {s serialState : Arm64.State}
    {events : List InstructionObservation}
    (path : Replay (image base) s fullCode events serialState) : events.length ≤ 34 := by
  rw [path.event_count]
  decide +kernel

private theorem schedule_from_replay {base : Address} (c : Invocation base) (env : c.Environment)
    {serialState : Arm64.State} {events : List InstructionObservation}
    (path : Replay (image base) c.cpu fullCode events serialState)
    (facts : SerialResult c serialState) :
    ∃ out, ScheduledExecution (image base) env 0 c.cpu events out ∧ NegResult c out ∧
      ∀ e ∈ events, CallAccess (negScope base c.cpu) (observedAccessEvent e) := by
  let small := clipped c
  obtain ⟨smallEvents, smallPath⟩ := native_path small
  have same : PublicRegisters (publicArgsFor 16 false) small.cpu c.cpu := by
    exact ⟨rfl, rfl, fun r hr => view_reg _ _ _⟩
  have trace := public_trace smallPath path same
  have eqScope : negScope base small.cpu = negScope base c.cpu := by
    simp [small, clipped, negScope, resultAddr, inputAddr]
  have perms : ScopedPermissions (negScope base small.cpu) small.cpu.mem := by
    rw [eqScope]
    change ScopedPermissions (negScope base c.cpu) (view (negScope base c.cpu) c.cpu).mem
    rw [view_mem]
    exact view_scoped _ _
  have held := smallPath.borrowed_accesses straight_line perms
  have owned : ∀ e ∈ events, CallAccess (negScope base c.cpu) (observedAccessEvent e) := by
    rw [← trace, ← eqScope]
    exact held
  obtain ⟨out, scheduled, states, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned path straight_line env owned 0 c.cpu rfl
    (fun _ _ => rfl)
  exact ⟨out, scheduled, transport_result c facts states cells, owned⟩

private theorem scheduledNeg {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu fullCode events (run c.cpu) ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 34 ∧ NegResult c out ∧
      ∀ e ∈ events, CallAccess (negScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path c
  obtain ⟨out, scheduled, result, accesses⟩ := schedule_from_replay c env path (serial_result c)
  exact ⟨out, events, path, scheduled, steps_bound path, result, accesses⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => negScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := NegResult
  stepBound := fun _ => 34
  scheduled := fun {base} c env events out => ScheduledExecution (image base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (image base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu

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
    have observed := public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal
end bls_fp_neg
end Crypto.BlsFpNeg.ARM64.Standard.Actual.Ambient
