import Proofs.BlsFpSqrt.ARMStandardEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

set_option maxRecDepth 20000
namespace Crypto.BlsFpSqrt.ARM64.Standard.Ambient

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped
  code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read64)

private theorem exclusive_cell (sc : BorrowScope) (m : Arm64.Memory) (p : Address)
    (owned : sc.exclusive p) : (Restricted.restrictMem sc m).cells p = m.cells p := by
  unfold Restricted.restrictMem Restricted.restrictPerm
  have held : sc.protected p := .inr owned
  rcases h : m.cells p with _ | ⟨_ | perm, byte⟩
  · simp [h]
  · simp [h, held]
  · cases perm <;> simp [h, held, owned]

structure Call (base : Address) where
  cpu : State
  active : cpu.status = .Running
  pc : cpu.pc = base
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  inputValid : (inputArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  stackValid : (frame cpu).Valid
  codeValid : ∀ i, (codeArea base i).Valid
  exponentValid : (exponentArea base).Valid
  oneValid : (oneArea base).Valid
  modulusValid : (modulusArea base).Valid
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  codeDisjoint : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  constantsDisjoint : ∀ p, (scope base cpu).exclusive p → ¬ constantsMember base p
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base p → cpu.mem.canRead p 1 = true
  inputReduced : (readWords cpu.mem (inputArea cpu).base).value < modulus
  exponentValue : (readWords cpu.mem (exponentArea base).base).value = exponent
  oneValue : (readWords cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (modulusArea base).base = modulusWords
  inverseValue : cpu.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 negInverse


private theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, inputArea, outputArea, frame, view_reg, view_sp]

private theorem readWords_view (sc : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (Restricted.restrictMem sc m) p = readWords m p := by
  simp only [readWords, restricted_read64]

private theorem inputValue_view (sc : BorrowScope) (s : State) :
    inputValue (view sc s) = inputValue s := by
  simp only [inputValue, inputArea, view_reg, view_mem, readWords_view]

private theorem code_size (base : Address) (i : Image) :
    (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i
  · change (wrapperImage 0#64).code.length ≤ 268
    exact Nat.le_of_eq wrapper_size
  · simp only [imageAt, codeArea, Crypto.BlsFpPow.ARM64.Standard.wrapperArea,
      Crypto.BlsFpPow.ARM64.Standard.wrapperImage, Crypto.Poly1305.ARM64.routineImage,
      Crypto.HMACSHA256.ARM64.programAt]
    exact Nat.le_of_eq power_size
  · simp only [imageAt, codeArea, Crypto.BlsFpMul.ARM64.StandardCall.imageRegion,
      Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage,
      Crypto.HMACSHA256.ARM64.programAt]
    exact Nat.le_of_eq product_size

private noncomputable def clip {base : Address} (c : Call base) : Invocation base := by
  let sc := scope base c.cpu
  let s := view sc c.cpu
  have inside : ∀ p, (inputArea c.cpu).Contains p → sc.protected p := by
    intro p hit
    exact .inl (.inr (.inr ⟨hit, fun out => c.outputInput p ⟨out, hit⟩⟩))
  refine {
    cpu := s
    active := c.active
    pc := c.pc
    alignedPC := c.alignedPC
    alignedSP := c.alignedSP
    returnAligned := c.returnAligned
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    exponentAligned := c.exponentAligned
    stackAvailable := c.stackAvailable
    inputValid := c.inputValid
    outputValid := c.outputValid
    stackValid := c.stackValid
    codeValid := c.codeValid
    exponentValid := c.exponentValid
    oneValid := c.oneValid
    modulusValid := c.modulusValid
    outputInput := c.outputInput
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    codeDisjoint := c.codeDisjoint
    constantsDisjoint := c.constantsDisjoint
    loaded := ?_
    permissions := ?_
    readInput := fun p hit => restrict_byte_read (inside p hit) (c.readInput p hit)
    writeOutput := fun p hit => restrict_byte_write (.inl hit) (c.writeOutput p hit)
    readStack := fun p hit => restrict_byte_read (.inr (.inr hit)) (c.readStack p hit)
    writeStack := fun p hit => restrict_byte_write (.inr hit) (c.writeStack p hit)
    readConstants := fun p hit => restrict_byte_read (.inl (.inr (.inl hit))) (c.readConstants p hit)
    inputReduced := by simpa only [s, inputArea, view_reg, view_mem, readWords_view] using c.inputReduced
    exponentValue := by simpa only [s, view_mem, readWords_view] using c.exponentValue
    oneValue := by simpa only [s, view_mem, readWords_view] using c.oneValue
    modulusValue := by simpa only [s, view_mem, readWords_view] using c.modulusValue
    inverseValue := by simpa only [s, view_mem, restricted_read64] using c.inverseValue }
  · intro i
    apply code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    have eq : (imageAt base i).base = (codeArea base i).base := by cases i <;> rfl
    rw [eq]
    exact caller_region_contains_offset _ (c.codeValid i) j (lt_of_lt_of_le hj (code_size base i))
  · change Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base (view sc c.cpu)) (view sc c.cpu).mem
    rw [scope_view]
    exact view_scoped _ _

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure SamePublic {base : Address} (c d : Call base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr
  status : accepted c.cpu = accepted d.cpu

def stackBound : Nat := stackBytes

structure Result {base : Address} (c : Call base) (out : State) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readWords out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  code : out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  live : out.status = .Running


def Scheduled {base : Address} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

set_option maxHeartbeats 3000000 in
private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) (clip c).cpu events out)
    (result : SerialResult (clip c) out) :
    ∃ actual, Scheduled c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  let small := clip c
  have start : small.cpu = view (scope base c.cpu) c.cpu := rfl
  have owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa only [show (clip c).cpu = small.cpu from rfl, start, scope_view] using
      native.borrowed_accesses small.permissions
  obtain ⟨serial, full, endpoint, frame⟩ := restore_linked_path native c.cpu start
  obtain ⟨actual, scheduled, cpu, cells⟩ := full.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have dest : readWords out.mem (outputArea c.cpu).base = readWords actual.mem (outputArea c.cpu).base := by
    rw [endpoint, view_mem, readWords_view]
    exact Crypto.BlsFpPow.ARM64.read_words_of_cells _ _ _ c.outputValid
      (by change 48 ≤ 48; decide) (fun p h => cells p (.inr (.inl h)))
  have entryProjection : CPUProjection small.cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection out = CPUProjection actual := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu small.cpu out actual entryProjection endProjection
    (serial_abi small native result)
  have input : inputValue (clip c).cpu = inputValue c.cpu := inputValue_view _ _
  refine ⟨actual, ⟨scheduled, serial, full, frame⟩, ⟨?_, ?_, ?_, ?_, abi, ?_, ?_⟩, owned⟩
  · intro n someValue
    rw [← dest]
    exact result.value n (input ▸ someValue)
  · intro no p inside
    have unchanged := result.failure (input ▸ no) p inside
    have owned : (scope base c.cpu).exclusive p := .inl inside
    rw [endpoint, start, view_mem, view_mem, exclusive_cell _ _ _ owned, exclusive_cell _ _ _ owned] at unchanged
    exact (cells p (.inr owned)).symm.trans unchanged
  · have g : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (s : State) => s.readReg64 .x0) endProjection
    exact g.symm.trans (result.code.trans (by rw [input]))
  · exact (congrArg State.pc endProjection).symm.trans result.pc
  · exact fun p held stack output => (cells p held).symm.trans (frame p (fun h => h.elim output stack))
  · exact (congrArg State.status endProjection).symm.trans result.live

private theorem paired {base : Address} {c d : Call base} (pub : SamePublic c d) :
    ∃ outS outT trace, trace.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) (clip c).cpu trace outS ∧
      LinkedExecution (imageAt base) (clip d).cpu trace outT ∧
      SerialResult (clip c) outS ∧ SerialResult (clip d) outT := by
  refine Standard.paired ⟨pub.stack, pub.input, pub.output, pub.link, ?_⟩
  change (reference (inputValue (view _ c.cpu))).isSome =
    (reference (inputValue (view _ d.cpu))).isSome
  simpa only [inputValue_view] using pub.status

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_sqrt

private theorem base_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    have own : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, trace, bound, native, _, facts, _⟩ := paired own
    obtain ⟨out, scheduled, value, permitted⟩ := realize c env native facts
    exact ⟨out, trace, scheduled, bound, value,
      fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ permitted e seen⟩
  · intro base c d envS envT shared _
    obtain ⟨_, _, trace, _, serialS, serialT, valueS, valueT⟩ := paired shared
    obtain ⟨outS, runS, _, _⟩ := realize c envS serialS valueS
    obtain ⟨outT, runT, _, _⟩ := realize d envT serialT valueT
    exact ⟨outS, outT, trace, (trace.map _).sum, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

def ScheduledFailure : Prop :=
  ∀ {base : Address} (c : Call base) (env : c.Environment), reference (inputValue c.cpu) = none →
    ∃ out events, Scheduled c env events out ∧ Result c out ∧
      events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(observedAccessEvent e).writes p

def requirements : Stateless.Requirements :=
  { specification.requirements with referenceAndSafety := specification.Complete ∧ ScheduledFailure }

theorem equal : Stateless.Equal requirements := by
  refine ⟨⟨base_equal.referenceAndSafety, ?_⟩, base_equal.concurrentExecution,
    base_equal.publicControlAndAddresses, base_equal.permittedDisclosures,
    base_equal.instructionTiming, base_equal.leafAndEffects⟩
  intro base c env no
  have failed : accepted (clip c).cpu = false := by
    change (reference (inputValue (view _ c.cpu))).isSome = false
    simp only [inputValue_view, no]
    rfl
  obtain ⟨_, events, bound, native, result, footprint⟩ := failed_trace (clip c) failed
  obtain ⟨out, scheduled, value, _⟩ := realize c env native result
  exact ⟨out, events, scheduled, value, bound, footprint⟩

#print axioms equal

end bls_fp_sqrt
end Crypto.BlsFpSqrt.ARM64.Standard.Ambient
