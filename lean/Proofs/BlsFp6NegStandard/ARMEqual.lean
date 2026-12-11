import Proofs.BlsFp6NegStandard.ARMSerial
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.BlsFp6NegStandard.ARMTrace
import Proofs.HMACSHA256.BorrowedNative

import Proofs.BlsFp6NegStandard.Limbs
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.BlsFp6NegStandard.ARM64

open Crypto.BlsFp6Neg
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg.ARM64 (publicArgs)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted checkStraightLine fragment_replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame)

def program (base : Word) : Arm64.Program := routineImage arm64Instructions base
def imageRegion (base : Address) : Region := ⟨base, 704⟩

def scopeAt (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (table s).Contains p ∨
    (fullRegion (leftAddr s)).Contains p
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

def answer (s : Arm64.State) : Coefficients := collect (laneAnswer s)

set_option maxHeartbeats 2500000 in
private theorem answer_reference (s : Arm64.State) (b : Boundary s) :
    (answer s).values = reference (leftInput s).bytes := by
  have each (lane : Fin 6) :
      (laneAnswer s lane).value =
        Crypto.BlsFpNeg.reference (readWords s.mem (laneRegion (leftAddr s) lane).base).bytes := by
    unfold laneAnswer
    simpa only [Crypto.BlsFpNeg.Result, Crypto.BlsFpNeg.ofLE_words] using
      Crypto.BlsFpNeg.negateWords_reference _ (b.leftCanonical lane)
  simp only [answer, collect, Coefficients.values, reference, leftInput, Coefficients.bytes,
    readCoefficients, Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Neg.reference]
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
    reference (leftInput c.cpu).bytes
  statusCode : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fullRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 24000 in
private theorem checked_code : checkStraightLine program 0 code = true := by decide +kernel

private structure SerialResult {base : Address} (c : Invocation base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = answerMemory c.cpu
  statusCode : serialState.readReg64 .x0 = 0#64
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  fieldValue : (answer c.cpu).values = reference (leftInput c.cpu).bytes
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

set_option maxRecDepth 24000 in
private theorem serial_result {base : Address} (c : Invocation base) :
    SerialResult c (execute c.cpu) := by
  obtain ⟨memory, ret, stack, running, statusCode⟩ := native c.cpu c.boundary
  exact ⟨memory, statusCode, ret, stack, running, answer_reference _ c.boundary,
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
  obtain ⟨memory, statusCode, ret, stack, running, fieldValue, regsSaved⟩ := facts
  unfold answerMemory at memory
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact fieldValue,
    (congrArg (fun s => s.readReg64 .x0) states).symm.trans statusCode,
    (congrArg Arm64.State.pc states).symm.trans ret,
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
    (path : Replay (program base) s code events serialState) : events.length ≤ 176 := by
  rw [path.event_count]
  decide +kernel

open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule replay_linked)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

def linkedImage (base : Word) : Unit → Arm64.Program := fun _ => program base

def modulusRegion (base : Address) : Region :=
  ⟨base + BitVec.ofInt 64 arm64ReferenceDelta, 48⟩

structure AmbientInvocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (program base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofInt 64 arm64ReferenceDelta) = modulusWords
  leftCanonical : ∀ lane, (readWords cpu.mem (laneRegion (leftAddr cpu) lane).base).value < modulus
  resultExtent : (fullRegion (resultAddr cpu)).Valid
  leftExtent : (fullRegion (leftAddr cpu)).Valid
  leftDisjoint : (fullRegion (resultAddr cpu)).Disjoint (fullRegion (leftAddr cpu))
  codeDisjoint : (fullRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fullRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedConstants : (modulusRegion base).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fullRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fullRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true


def AmbientInvocation.Environment {base : Address} (c : AmbientInvocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

set_option maxRecDepth 32768 in
private noncomputable def clipped {base : Word} (c : AmbientInvocation base) : Invocation base := by
  let cpu := view (scopeAt base c.cpu) c.cpu
  have tableBase : (table cpu).base = (modulusRegion base).base := by
    change c.cpu.pc + _ = base + _
    rw [c.pc]
  have tableEq : table cpu = modulusRegion base := by
    unfold table modulusRegion
    change Region.mk (c.cpu.pc + _) 48 = _
    rw [c.pc]
  have readLeft p (held : (fullRegion (leftAddr cpu)).Contains p) :
      cpu.mem.canRead p 1 = true := restrict_byte_read (.inl (.inr (.inr held))) (c.readLeft p held)
  have readConstants p (held : (table cpu).Contains p) :
      cpu.mem.canRead p 1 = true := by
    have owned : (scopeAt base c.cpu).protected p := .inl (.inr (.inl held))
    exact restrict_byte_read owned (c.readConstants p (tableEq ▸ held))
  have writeResult p (held : (fullRegion (resultAddr cpu)).Contains p) :
      cpu.mem.canWrite p 1 = true := restrict_byte_write held (c.writeResult p held)
  have nthFits (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
    have := i.isLt
    omega
  have laneFits (lane i : Fin 6) : 48 * lane.val + i.val * 8 + 8 ≤ 288 := by
    have := lane.isLt
    have := nthFits i
    omega
  refine ⟨cpu, c.pc, ?_, code_view c.code (fun i valid =>
    .inl (.inl (caller_region_contains_offset _ c.codeExtent i valid))), c.codeExtent,
    c.codeDisjoint, c.alignedResult, c.alignedLeft, tableBase.symm ▸ c.alignedConstants,
    c.alignedStack, c.alignedReturn, view_scoped _ _⟩
  refine ⟨c.live, c.resultExtent, c.leftExtent, .inr c.leftDisjoint,
    tableEq.symm ▸ c.constantsExtent, tableEq.symm ▸ c.constantsDisjoint, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [tableBase, modulusRegion, cpu, view_mem, readWords, restricted_read64] using c.constantsMatch
  · intro i
    exact caller_region_read _ _ (tableEq.symm ▸ c.constantsExtent) readConstants _ _ (nthFits i)
  · intro lane i
    change cpu.mem.canRead ((leftAddr cpu + BitVec.ofNat 64 (48 * lane.val)) +
      BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ c.leftExtent readLeft _ _ (laneFits lane i)
  · intro lane i
    change cpu.mem.canWrite ((resultAddr cpu + BitVec.ofNat 64 (48 * lane.val)) +
      BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ c.resultExtent writeResult _ _ (laneFits lane i)
  · intro lane
    simpa only [cpu, leftAddr, view_reg, view_mem, readWords, restricted_read64] using c.leftCanonical lane

structure AmbientResult {base : Address} (c : AmbientInvocation base) (out : Arm64.State) : Prop where
  exactWords : readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readCoefficients out.mem (resultAddr c.cpu)).values =
    ethlibReference (leftInput c.cpu).bytes
  canonical : (readCoefficients out.mem (resultAddr c.cpu)).canonical
  statusCode : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fullRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def AmbientSchedule {base : Word} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List InstructionObservation) (out : Arm64.State) : Prop :=
  LinkedSchedule (linkedImage base) env 0 c.cpu seen out ∧
    ∃ serial, LinkedExecution (linkedImage base) c.cpu seen serial ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem ambient_call {base : Word} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out events, Replay (program base) (clipped c).cpu code events (execute (clipped c).cpu) ∧
      AmbientSchedule c env events out ∧
      events.length ≤ 176 ∧ AmbientResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path (clipped c)
  let linked : LinkedExecution (linkedImage base) (clipped c).cpu events (execute (clipped c).cpu) :=
    replay_linked (routine := ()) path straight_line
  have access : ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) :=
    path.borrowed_accesses straight_line (clipped c).permissions
  obtain ⟨serial, actual, projected, frame⟩ := restore_linked_path linked c.cpu rfl
  obtain ⟨out, scheduled, state, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  have final : CPUProjection (execute (clipped c).cpu) = CPUProjection out := by
    rw [projected]
    exact state
  let viewed := view (scopeAt base c.cpu) out
  have viewedFinal : CPUProjection (execute (clipped c).cpu) = CPUProjection viewed := final
  have held : SameCellsOn (scopeAt base (clipped c).cpu).protected (execute (clipped c).cpu).mem viewed.mem := by
    intro addr owned
    have bytes := cells addr owned
    rw [projected, view_mem, show viewed.mem = _ from view_mem _ _]
    simp only [Crypto.BlsFp6Mul.RISCV64.restrictMem]
    rw [bytes]
  have result := transport_result (clipped c) (serial_result (clipped c)) viewedFinal held
  have inView : leftInput (clipped c).cpu = leftInput c.cpu := by
    simp only [clipped, leftInput, leftAddr, view_mem, view_reg, readCoefficients, readWords, restricted_read64]
  have sameABI : ModeledCPUABI c.cpu out := by
    obtain ⟨ints, sp, vec, fp, thread⟩ := result.abi
    refine ⟨?_, sp, vec, fp, thread⟩
    funext i
    have each := congrFun ints i
    simpa only [nonvolatile, viewed, clipped, view_reg] using each
  have readOut : readCoefficients viewed.mem (resultAddr (clipped c).cpu) =
      readCoefficients out.mem (resultAddr c.cpu) := by
    simp only [viewed, clipped, resultAddr, view_mem, view_reg, readCoefficients, readWords, restricted_read64]
  have answerView : answer (clipped c).cpu = answer c.cpu := by
    unfold answer
    apply congrArg collect
    funext lane
    unfold laneAnswer
    simp only [clipped, leftAddr, view_mem, view_reg, readWords, restricted_read64]
  have canonicalInput : (leftInput c.cpu).canonical :=
    ⟨⟨c.leftCanonical 0, c.leftCanonical 1⟩, ⟨c.leftCanonical 2, c.leftCanonical 3⟩,
      ⟨c.leftCanonical 4, c.leftCanonical 5⟩⟩
  have legacyValue : (readCoefficients out.mem (resultAddr c.cpu)).values =
      reference (leftInput c.cpu).bytes := by
    rw [← readOut]
    simpa only [inView] using result.fieldValue
  have value := legacyValue.trans (reference_eq_ethlib _ canonicalInput)
  refine ⟨out, events, path, ⟨scheduled, serial, actual, frame⟩, steps_bound path, ?_, access⟩
  exact ⟨readOut.symm.trans (result.exactWords.trans answerView), value,
    output_canonical canonicalInput value, result.statusCode, result.returns, result.live, sameABI,
    fun addr owned outside => (cells addr owned).symm.trans (frame addr outside)⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := AmbientResult
  stepBound := fun _ => 176
  scheduled := fun c env events out => AmbientSchedule c env events out
  costed := fun c env profile events out cost =>
    AmbientSchedule c env events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (publicArgs false) a.cpu b.cpu

namespace bls_fp6_neg

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 32768 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := ambient_call call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := ambient_call a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := ambient_call b envB
    have sameViewed : PublicRegisters (publicArgs false) (clipped a).cpu (clipped b).cpu := by
      exact ⟨same.pc, same.stack, fun r used => same.values r used⟩
    rw [← public_trace runA runB sameViewed] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal
end bls_fp6_neg
end Crypto.BlsFp6NegStandard.ARM64
