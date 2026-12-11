import Proofs.BlsFp2NegStandard.ARMSerial
import Proofs.BlsFp2NegStandard.ARMTrace
import Proofs.BlsFp2Add.ARMEqual
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.BlsFp2NegStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (original_words words_from_read lowOutside high_outside)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFpNeg.ARM64 (publicArgs)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted checkStraightLine fragment_replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame)

def program (base : Word) : Arm64.Program := routineImage arm64Instructions base

def imageRegion (base : Address) : Region := ⟨base, 240⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x1
def leftAddr (s : Arm64.State) := s.readReg64 .x0
def fieldRegion (base : Address) : Region := ⟨base, 96⟩

def modulusRegion (base : Address) : Region :=
  ⟨base + BitVec.ofInt 64 arm64ReferenceDelta, 48⟩

def scopeAt (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (modulusRegion base).Contains p ∨
    (fieldRegion (leftAddr s)).Contains p
  exclusive p := (fieldRegion (resultAddr s)).Contains p

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (program base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofInt 64 arm64ReferenceDelta) = modulusWords
  leftValid : (readCoefficients cpu.mem (leftAddr cpu)).canonical
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  leftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedConstants : (modulusRegion base).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
  have := i.isLt
  omega

private def laneStart (high : Bool) : Nat := if high then 48 else 0

private theorem lane_offset (high : Bool) : offset high = BitVec.ofNat 64 (laneStart high) := by
  cases high <;> rfl

private def phaseEntry (high : Bool) (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc + BitVec.ofNat 64 (phaseStart high)}

private theorem entry_pool {base : Address} (c : Invocation base) (high : Bool) :
    constantAddr high (phaseEntry high c.cpu) = (modulusRegion base).base := by
  cases high <;> simp [phaseEntry, constantAddr, phaseStart, modulusRegion, c.pc, BitVec.add_assoc] <;> rfl

private theorem laneFits (high : Bool) (i : Fin 6) : laneStart high + i.val * 8 + 8 ≤ 96 := by
  have bound := nth_inside i
  cases high <;> simp [laneStart] <;> omega

private theorem Invocation.operands {base : Address} (c : Invocation base) (high : Bool) :
    Operands high (phaseEntry high c.cpu) := by
  have leftRead : Reads c.cpu.mem (leftAddr c.cpu + offset high) := by
    intro i
    rw [lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ c.leftExtent c.readLeft _ _ (laneFits high i)
  have outWrite : Writes c.cpu.mem (resultAddr c.cpu + offset high) := by
    intro i
    rw [lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ c.resultExtent c.writeResult _ _ (laneFits high i)
  refine ⟨leftRead, ?_, ?_, outWrite⟩
  · rw [entry_pool]
    exact fun i => caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · rw [entry_pool]
    exact c.constantsMatch

private theorem narrow_valid {p : Word} (valid : (fieldRegion p).Valid) :
    (Region.mk p 48).Valid := by
  change p.toNat + 96 ≤ 2 ^ 64 at valid
  change p.toNat + 48 ≤ 2 ^ 64
  omega

private theorem Invocation.upper {base : Address} (c : Invocation base) : SecondCoefficient c.cpu := by
  refine ⟨c.operands true,
    high_outside _ _ c.resultExtent c.leftExtent (.inr c.leftDisjoint), ?_⟩
  intro i
  have addr : constantAddr false c.cpu = (modulusRegion base).base := by
    simpa [phaseEntry, phaseStart] using entry_pool c false
  rw [addr]
  apply caller_outside_delta _ (narrow_valid c.resultExtent)
  intro overlap
  have inside := caller_region_contains_offset _ c.constantsExtent i.val i.isLt
  have inDst : (fieldRegion (resultAddr c.cpu)).Contains ((modulusRegion base).base + BitVec.ofNat 64 i.val) := by
    simp only [Region.Contains, fieldRegion] at overlap ⊢
    exact ⟨overlap.1, by have hi := overlap.2; omega⟩
  exact c.constantsDisjoint _ ⟨inDst, inside⟩

private theorem resultByteHeld {base : Address} (c : Invocation base) (high : Bool) (i : Fin 6) (j : Fin 8) :
    (scopeAt base c.cpu).protected
      (resultAddr c.cpu + offset high + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [lane_offset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultExtent
  change laneStart high + (8 * i.val + j.val) < 96
  have fit := laneFits high i
  have jFit := j.isLt
  omega

def leftInput (s : Arm64.State) : Coefficients := readCoefficients s.mem (leftAddr s)
def answer (s : Arm64.State) : Coefficients := negateCoefficients (leftInput s)

def answerMemory (s : Arm64.State) : Arm64.Memory :=
  writeWords (writeWords s.mem (resultAddr s) (answer s).c0) (resultAddr s + 48#64) (answer s).c1

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readCoefficients out.mem (resultAddr c.cpu)).values =
    ethlibReference (leftInput c.cpu).bytes
  statusCode : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem checked_code : checkStraightLine program 0 code = true := by decide +kernel

private structure SerialResult {base : Address} (c : Invocation base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = answerMemory c.cpu
  statusCode : serialState.readReg64 .x0 = 0#64
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  fieldValue : (answer c.cpu).values = ethlibReference (leftInput c.cpu).bytes
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

private theorem serial_result {base : Address} (c : Invocation base) :
    SerialResult c (execute c.cpu) := by
  have low : Operands false c.cpu := by
    have entry : phaseEntry false c.cpu = c.cpu := by
      simp [phaseEntry, phaseStart]
    exact entry ▸ c.operands false
  obtain ⟨memory, ret, stack, running, codeZero⟩ := serial c.cpu c.live low c.upper
  exact ⟨memory, codeZero, ret, stack, running, coefficients_ethlib _ c.leftValid,
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel)⟩

private theorem native_path {base : Address} (c : Invocation base) :
    ∃ events, Replay (program base) c.cpu code events (execute c.cpu) := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay checked_code entry c.code ((serial_result c).running.trans c.live)

attribute [local irreducible] execute

private theorem serial_words (s : Arm64.State) (high : Bool) :
    readWords (answerMemory s) (resultAddr s + offset high) =
      (if high then (answer s).c1 else (answer s).c0) := by
  cases high
  · have zero : offset false = 0#64 := rfl
    rw [zero, BitVec.add_zero, answerMemory, original_words _ _ _ _ (lowOutside _)]
    apply words_from_read
    intro i
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  · apply words_from_read
    intro i
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)

private theorem result_words {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = answerMemory c.cpu) :
    readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu := by
  have words (high : Bool) : readWords out.mem (resultAddr c.cpu + offset high) =
      (if high then (answer c.cpu).c1 else (answer c.cpu).c0) := by
    have reads (i : Fin 6) :
        out.mem.read64 (resultAddr c.cpu + offset high + BitVec.ofNat 64 (8 * i.val)) =
          serialState.mem.read64 (resultAddr c.cpu + offset high + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c high i j)).symm)
    have result := serial_words c.cpu high
    rw [← memory] at result
    apply words_from_read
    intro i
    rw [reads, ← result]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  have zero : offset false = 0#64 := rfl
  have lo := words false
  have hi := words true
  rw [zero, BitVec.add_zero] at lo
  generalize answer c.cpu = target at lo hi ⊢
  cases target
  simp [readCoefficients] at lo hi ⊢
  exact ⟨lo, hi⟩

private theorem transport_result {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    (facts : SerialResult c serialState) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem) : Result c out := by
  obtain ⟨memory, codeZero, ret, stack, running, fieldValue, regsSaved⟩ := facts
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact fieldValue, ?_, (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live), ?_, ?_⟩
  · have agree := congrArg (fun s : Arm64.State => s.readReg64 .x0) states
    simpa only [projection_read64, codeZero] using agree.symm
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
      rw [memory, answerMemory]
      have distance := caller_outside_delta _ c.resultExtent p outside
      change 96 ≤ (p - resultAddr c.cpu).toNat at distance
      unfold writeWords
      rw [writeWords_outside, writeWords_outside]
      · exact Nat.le_trans (by decide : 48 ≤ 96) distance
      · rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
        change 48 ≤ (2 ^ 64 - 48 + (p - resultAddr c.cpu).toNat) % 2 ^ 64
        have bound := (p - resultAddr c.cpu).isLt
        omega)

private theorem straight_line : code.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted checked_code

private theorem steps_bound {base : Address} {s serialState : Arm64.State}
    {events : List InstructionObservation}
    (path : Replay (program base) s code events serialState) : events.length ≤ 60 := by
  rw [path.event_count]
  decide +kernel


open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule replay_linked)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

def linkedImage (base : Word) : Unit → Arm64.Program := fun _ => program base

structure AmbientInvocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (program base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofInt 64 arm64ReferenceDelta) = modulusWords
  leftValid : (readCoefficients cpu.mem (leftAddr cpu)).canonical
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  leftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedConstants : (modulusRegion base).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true


def AmbientInvocation.Environment {base : Address} (c : AmbientInvocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

set_option maxRecDepth 32768 in
private noncomputable def clipped {base : Word} (c : AmbientInvocation base) : Invocation base where
  cpu := view (scopeAt base c.cpu) c.cpu
  pc := c.pc
  live := c.live
  code := code_view c.code (fun i valid =>
    .inl (.inl (caller_region_contains_offset _ c.codeExtent i valid)))
  codeExtent := c.codeExtent
  constantsExtent := c.constantsExtent
  constantsMatch := by
    simpa only [view_mem, readWords, restricted_read64] using c.constantsMatch
  leftValid := by
    simpa only [readCoefficients, leftAddr, view_mem, view_reg, readWords, restricted_read64] using c.leftValid
  resultExtent := c.resultExtent
  leftExtent := c.leftExtent
  leftDisjoint := c.leftDisjoint
  codeDisjoint := c.codeDisjoint
  constantsDisjoint := c.constantsDisjoint
  alignedResult := c.alignedResult
  alignedLeft := c.alignedLeft
  alignedConstants := c.alignedConstants
  alignedStack := c.alignedStack
  alignedReturn := c.alignedReturn
  readLeft := fun p held => restrict_byte_read (.inl (.inr (.inr held))) (c.readLeft p held)
  readConstants := fun p held => restrict_byte_read (.inl (.inr (.inl held))) (c.readConstants p held)
  writeResult := fun p held => restrict_byte_write held (c.writeResult p held)
  permissions := view_scoped _ _

structure AmbientResult {base : Address} (c : AmbientInvocation base) (out : Arm64.State) : Prop where
  exactWords : readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readCoefficients out.mem (resultAddr c.cpu)).values =
    ethlibReference (leftInput c.cpu).bytes
  statusCode : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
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
      events.length ≤ 60 ∧ AmbientResult c out ∧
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
  refine ⟨out, events, path, ⟨scheduled, serial, actual, frame⟩, steps_bound path, ?_, access⟩
  exact ⟨by rw [← readOut]; simpa only [answer, inView] using result.exactWords,
    by rw [← readOut]; simpa only [inView] using result.fieldValue,
    result.statusCode, result.returns, result.live, sameABI,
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
  stepBound := fun _ => 60
  scheduled := fun c env events out => AmbientSchedule c env events out
  costed := fun c env profile events out cost =>
    AmbientSchedule c env events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (publicArgs false) a.cpu b.cpu

namespace bls_fp2_neg

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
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
end bls_fp2_neg
end Crypto.BlsFp2NegStandard.ARM64
