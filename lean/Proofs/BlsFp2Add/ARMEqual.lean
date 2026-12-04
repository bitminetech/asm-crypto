import Proofs.BlsFp2Add.ARMSerial
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted checkStraightLine fragment_replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame)

def program (base : Word) : Arm64.Program := routineImage arm64Instructions base

def imageRegion (base : Address) : Region := ⟨base, 268⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x0
def leftAddr (s : Arm64.State) := s.readReg64 .x1
def rightAddr (s : Arm64.State) := s.readReg64 .x2
def fieldRegion (base : Address) : Region := ⟨base, 96⟩

def modulusRegion (base : Address) : Region :=
  ⟨base + BitVec.ofInt 64 arm64ReferenceDelta, 48⟩

def scopeAt (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (modulusRegion base).Contains p ∨
    (((fieldRegion (leftAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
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
  rightValid : (readCoefficients cpu.mem (rightAddr cpu)).canonical
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  leftAlias : resultAddr cpu = leftAddr cpu ∨ (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  rightAlias : resultAddr cpu = rightAddr cpu ∨ (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedRight : (rightAddr cpu).toNat % 8 = 0
  alignedConstants : (modulusRegion base).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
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
  have rightRead : Reads c.cpu.mem (rightAddr c.cpu + offset high) := by
    intro i
    rw [lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ c.rightExtent c.readRight _ _ (laneFits high i)
  have outWrite : Writes c.cpu.mem (resultAddr c.cpu + offset high) := by
    intro i
    rw [lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ c.resultExtent c.writeResult _ _ (laneFits high i)
  refine ⟨leftRead, rightRead, ?_, ?_, outWrite, ?_, ?_⟩
  · rw [entry_pool]
    exact fun i => caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · rw [entry_pool]
    exact c.constantsMatch
  · cases high
    · change (readWords c.cpu.mem (leftAddr c.cpu + offset false)).value < modulus
      rw [show offset false = 0#64 from rfl, BitVec.add_zero]
      exact c.leftValid.1
    · exact c.leftValid.2
  · cases high
    · change (readWords c.cpu.mem (rightAddr c.cpu + offset false)).value < modulus
      rw [show offset false = 0#64 from rfl, BitVec.add_zero]
      exact c.rightValid.1
    · exact c.rightValid.2

private theorem narrow_valid {p : Word} (valid : (fieldRegion p).Valid) :
    (Region.mk p 48).Valid := by
  change p.toNat + 96 ≤ 2 ^ 64 at valid
  change p.toNat + 48 ≤ 2 ^ 64
  omega

theorem high_outside (dst src : Word) (destination : (fieldRegion dst).Valid)
    (source : (fieldRegion src).Valid)
    (overlapAllowed : dst = src ∨ (fieldRegion dst).Disjoint (fieldRegion src)) (i : Fin 48) :
    48 ≤ (src + 48#64 + BitVec.ofNat 64 i.val - dst).toNat := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases overlapAllowed with rfl | disjoint
  · rw [address_delta, BitVec.toNat_ofNat]
    have hi := i.isLt
    omega
  · apply caller_outside_delta _ (narrow_valid destination)
    intro overlap
    have srcHi : 48 + i.val < 96 := by have hi := i.isLt; omega
    have inSrc := caller_region_contains_offset _ source _ srcHi
    have inDst : (fieldRegion dst).Contains (src + BitVec.ofNat 64 (48 + i.val)) := by
      simp only [Region.Contains, fieldRegion] at overlap ⊢
      exact ⟨overlap.1, by have hi := overlap.2; omega⟩
    exact disjoint _ ⟨inDst, inSrc⟩

private theorem Invocation.upper {base : Address} (c : Invocation base) : SecondCoefficient c.cpu := by
  refine ⟨c.operands true,
    high_outside _ _ c.resultExtent c.leftExtent c.leftAlias,
    high_outside _ _ c.resultExtent c.rightExtent c.rightAlias, ?_⟩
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
def rightInput (s : Arm64.State) : Coefficients := readCoefficients s.mem (rightAddr s)
def answer (s : Arm64.State) : Coefficients := addCoefficients (leftInput s) (rightInput s)

def answerMemory (s : Arm64.State) : Arm64.Memory :=
  writeWords (writeWords s.mem (resultAddr s) (answer s).c0) (resultAddr s + 48#64) (answer s).c1

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readCoefficients out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readCoefficients out.mem (resultAddr c.cpu)).values =
    reference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem checked_code : checkStraightLine program 0 code = true := by decide +kernel

private structure SerialResult {base : Address} (c : Invocation base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = answerMemory c.cpu
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  fieldValue : (answer c.cpu).values = reference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

private theorem serial_result {base : Address} (c : Invocation base) :
    SerialResult c (execute c.cpu) := by
  have low : Operands false c.cpu := by
    have entry : phaseEntry false c.cpu = c.cpu := by
      simp [phaseEntry, phaseStart]
    exact entry ▸ c.operands false
  obtain ⟨memory, ret, stack, running⟩ := serial c.cpu c.live low c.upper
  exact ⟨memory, ret, stack, running, coefficients_reference _ _ c.leftValid c.rightValid,
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel)⟩

private theorem native_path {base : Address} (c : Invocation base) :
    ∃ events, Replay (program base) c.cpu code events (execute c.cpu) := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay checked_code entry c.code ((serial_result c).running.trans c.live)

attribute [local irreducible] execute

theorem lowOutside (p : Word) (j : Fin 48) :
    48 ≤ (p + BitVec.ofNat 64 j.val - (p + 48#64)).toNat := by
  have lt := j.isLt
  have digit : (BitVec.ofNat 64 j.val).toNat = j.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [bv_add_sub_add_left, BitVec.toNat_sub, digit]
  change 48 ≤ (2 ^ 64 - 48 + j.val) % 2 ^ 64
  omega

theorem words_from_read (m : Arm64.Memory) (p : Word) (words : Words)
    (readback : ∀ i : Fin 6, m.read64 (p + BitVec.ofNat 64 (8 * i.val)) = nthWord words i.val) :
    readWords m p = words := by
  have h0 := readback 0
  have h1 := readback 1
  have h2 := readback 2
  have h3 := readback 3
  have h4 := readback 4
  have h5 := readback 5
  cases words
  simp [readWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5⟩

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
  obtain ⟨memory, ret, stack, running, fieldValue, regsSaved⟩ := facts
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact fieldValue, (congrArg Arm64.State.pc states).symm.trans ret,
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
    (path : Replay (program base) s code events serialState) : events.length ≤ 67 := by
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
      events.length ≤ 67 ∧ Result c out ∧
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
  stepBound := fun _ => 67
  scheduled := fun {base} c env events out => ScheduledExecution (program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu

namespace bls_fp2_add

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
    have observed := trace_of_public_for runA runB same (by decide +kernel)
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal
end bls_fp2_add
end Crypto.BlsFp2Add.ARM64
