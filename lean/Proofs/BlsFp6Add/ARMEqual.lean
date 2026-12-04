import Proofs.BlsFp6Add.ARMSerial
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.KzgFrSub.ARMTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted checkStraightLine fragment_replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame)

def program (base : Word) : Arm64.Program := routineImage arm64Instructions base
def imageRegion (base : Address) : Region := ⟨base, 796⟩

def scopeAt (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (table s).Contains p ∨
    (((fullRegion (leftAddr s)).Contains p ∨ (fullRegion (rightAddr s)).Contains p) ∧
      ¬(fullRegion (resultAddr s)).Contains p)
  exclusive p := (fullRegion (resultAddr s)).Contains p

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  boundary : Boundary cpu
  code : (program base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  codeDisjoint : (fullRegion (resultAddr cpu)).Disjoint (imageRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedRight : (rightAddr cpu).toNat % 8 = 0
  alignedConstants : (table cpu).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

def collect (word : Fin 6 → Words) : Coefficients :=
  ⟨⟨word 0, word 1⟩, ⟨word 2, word 3⟩, ⟨word 4, word 5⟩⟩

def readCoefficients (m : Arm64.Memory) (base : Word) : Coefficients :=
  collect (fun i => readWords m (laneRegion base i).base)

def leftInput (s : Arm64.State) : Coefficients := readCoefficients s.mem (leftAddr s)
def rightInput (s : Arm64.State) : Coefficients := readCoefficients s.mem (rightAddr s)

def answer (s : Arm64.State) : Coefficients := collect (laneAnswer s)

set_option maxHeartbeats 2500000 in
private theorem answer_reference (s : Arm64.State) (b : Boundary s) :
    (answer s).values = reference (leftInput s).bytes (rightInput s).bytes := by
  have each (lane : Fin 6) :
      (laneAnswer s lane).value =
        Crypto.BlsFpAdd.reference (readWords s.mem (laneRegion (leftAddr s) lane).base).bytes
          (readWords s.mem (laneRegion (rightAddr s) lane).base).bytes := by
    unfold laneAnswer
    exact Crypto.BlsFpAdd.residues_reference _ _ (b.leftCanonical lane) (b.rightCanonical lane)
  simp only [answer, collect, Coefficients.values, reference, leftInput, rightInput, Coefficients.bytes,
    readCoefficients, Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.reference]
  exact Prod.ext (Prod.ext (each 0) (each 1))
    (Prod.ext (Prod.ext (each 2) (each 3)) (Prod.ext (each 4) (each 5)))

def answerMemory (s : Arm64.State) : Arm64.Memory := prefixMemory s 6

private theorem resultByteHeld {base : Address} (c : Invocation base) (lane : Fin 6) (i : Fin 6) (j : Fin 8) :
    (scopeAt base c.cpu).protected
      ((laneRegion (resultAddr c.cpu) lane).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply lane_in_full c.boundary.destination lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (lane_valid _ c.boundary.destination lane)
  change 8 * i.val + j.val < 48
  have := i.isLt
  have := j.isLt
  omega

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readCoefficients out.mem (resultAddr c.cpu)).values =
    reference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fullRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 24000 in
private theorem checked_code : checkStraightLine program 0 code = true := by decide +kernel

private structure SerialResult {base : Address} (c : Invocation base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = answerMemory c.cpu
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  fieldValue : (answer c.cpu).values = reference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

set_option maxRecDepth 24000 in
private theorem serial_result {base : Address} (c : Invocation base) :
    SerialResult c (execute c.cpu) := by
  obtain ⟨memory, ret, stack, running⟩ := native c.cpu c.boundary
  exact ⟨memory, ret, stack, running, answer_reference _ c.boundary,
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel)⟩

private theorem native_path {base : Address} (c : Invocation base) :
    ∃ events, Replay (program base) c.cpu code events (execute c.cpu) := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay checked_code entry c.code ((serial_result c).running.trans c.boundary.live)

attribute [local irreducible] execute laneAnswer answer answerMemory

private theorem result_words {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = prefixMemory c.cpu 6) :
    readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu := by
  have words (lane : Fin 6) :
      readWords out.mem (laneRegion (resultAddr c.cpu) lane).base = laneAnswer c.cpu lane := by
    let p := (laneRegion (resultAddr c.cpu) lane).base
    have reads (i : Fin 6) : out.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c lane i j)).symm)
    have written : readWords serialState.mem p = laneAnswer c.cpu lane :=
      (congrArg (fun m => readWords m p) memory).trans
        (read_written _ _ _ c.boundary.destination lane 6 lane.isLt)
    apply words_from_read
    intro i
    rw [reads, ← written]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  unfold readCoefficients answer
  exact congrArg collect (funext words)

private theorem transport_result {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (facts : SerialResult c serialState) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem) : Result c out := by
  obtain ⟨memory, ret, stack, running, fieldValue, regsSaved⟩ := facts
  unfold answerMemory at memory
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact fieldValue, (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.boundary.live), ?_, ?_⟩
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
    exact (cells p held).symm.trans ((congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
      (prefix_frame c.cpu.mem (resultAddr c.cpu) (laneAnswer c.cpu) c.boundary.destination 6 p outside))

private theorem straight_line : code.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted checked_code

set_option maxRecDepth 24000 in
private theorem steps_bound {base : Address} {s serialState : Arm64.State}
    {events : List InstructionObservation}
    (path : Replay (program base) s code events serialState) : events.length ≤ 199 := by
  rw [path.event_count]
  decide +kernel

private theorem schedule_from_replay {base : Address} (c : Invocation base) (env : c.Environment)
    {serialState : Arm64.State} {events : List InstructionObservation}
    (path : Replay (program base) c.cpu code events serialState)
    (facts : SerialResult c serialState) :
    ∃ out, ScheduledExecution (program base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, scheduled, states, cells⟩ := path.scheduled straight_line env c.permissions 0 c.cpu rfl
    (fun _ _ => rfl)
  exact ⟨out, scheduled, transport_result c facts states cells,
    path.borrowed_accesses straight_line c.permissions⟩

private theorem scheduleCall {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (program base) c.cpu code events (execute c.cpu) ∧
      ScheduledExecution (program base) env 0 c.cpu events out ∧
      events.length ≤ 199 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path c
  obtain ⟨out, scheduled, result, accesses⟩ := schedule_from_replay c env path (serial_result c)
  exact ⟨out, events, path, scheduled, steps_bound path, result, accesses⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 199
  scheduled := fun {base} c env events out => ScheduledExecution (program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu

namespace bls_fp6_add

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 24000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduleCall call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduleCall a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduleCall b envB
    have observed := trace_of_public_for runA runB same (by decide +kernel)
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal
end bls_fp6_add
end Crypto.BlsFp6Add.ARM64
