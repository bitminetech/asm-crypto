import Proofs.BlsG2Affine.ARMEqual
import Proofs.KzgFrPow.ARMFPCR
import Proofs.BlsFp2SquareStandard.ARMClipped

namespace Crypto.BlsG2Affine.ARM64.Ambient

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped
  code_view restrict_byte_read restrict_byte_write restore_linked_path readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, inputArea, outputArea, layout, frame, view_reg, view_sp]

private theorem words_view (sc : BorrowScope) (s : State) (p : Address) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, restricted_read64]

private theorem fp2_view (sc : BorrowScope) (s : State) (p : Address) :
    Crypto.BlsFp6Neg.readFp2 (view sc s).mem p = Crypto.BlsFp6Neg.readFp2 s.mem p := by
  unfold Crypto.BlsFp6Neg.readFp2
  rw [words_view, words_view]

private theorem input_view (sc : BorrowScope) (s : State) :
    inputPoint (view sc s) = inputPoint s := by
  unfold inputPoint Crypto.BlsFp6Neg.readFp6
  simp only [layout, view_reg, fp2_view]

private theorem inverse_extent (base : Address) (i : InverseImage) :
    (Crypto.BlsFp2Inverse.ARM64.imageAt base i).base =
      (Crypto.BlsFp2Inverse.ARM64.codeArea base i).base ∧
    (Crypto.BlsFp2Inverse.ARM64.imageAt base i).code.length =
      (Crypto.BlsFp2Inverse.ARM64.codeArea base i).bytes := by
  cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨(Crypto.BlsFp2Inverse.ARM64.nested_product_address base).symm, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem multiply_extent (base : Address) :
    (Crypto.BlsFp2MulStandard.ARM64.image base).code.length = 4720 := by
  change (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code.length = 4720
  decide +kernel

private theorem wrapper_extent (base : Address) : (imageAt base .wrapper).code.length = 260 := by
  change (imageAt 0#64 .wrapper).code.length = 260
  decide +kernel

private theorem code_size (base : Address) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
      (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl, Nat.le_of_eq (wrapper_extent base)⟩
  | multiply => exact ⟨rfl, Nat.le_of_eq (multiply_extent _)⟩
  | square i =>
    have extent := Crypto.BlsFp2SquareStandard.ARM64.program_extent (squareBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩
  | inverse i =>
    have extent := inverse_extent (inverseBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩

private noncomputable def clip {base : Address} (c : Invocation base) : ClosedInvocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    live := c.live
    alignedPC := c.alignedPC
    alignedSP := c.alignedSP
    alignedReturn := c.alignedReturn
    alignedInput := c.alignedInput
    alignedOutput := c.alignedOutput
    stackAvailable := c.stackAvailable
    validInput := c.validInput
    validOutput := c.validOutput
    inputOutput := c.inputOutput
    inputStack := c.inputStack
    outputStack := c.outputStack
    validCode := c.validCode
    loaded := ?_
    mulPoolValid := c.mulPoolValid
    validSquare := c.validSquare
    exponentValid := c.exponentValid
    exponentAligned := c.exponentAligned
    oneValid := c.oneValid
    modulusValid := c.modulusValid
    inverseAddValid := c.inverseAddValid
    inverseNegateValid := c.inverseNegateValid
    squarePoolValid := c.squarePoolValid
    noCodeWrite := ?_
    noConstantWrite := ?_
    readInput := fun p h => restrict_byte_read (.inl (.inr (.inr h))) (c.readInput p h)
    writeOutput := fun p h => restrict_byte_write (.inl h) (c.writeOutput p h)
    readStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_byte_write (.inr h) (c.writeStack p h)
    readConstants := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.readConstants p h)
    canonical := by rw [input_view]; exact c.canonical
    exponentValue := by simpa only [words_view] using c.exponentValue
    oneValue := by simpa only [words_view] using c.oneValue
    modulusValue := by simpa only [words_view] using c.modulusValue
    inverseValue := by simpa only [view_mem, restricted_read64] using c.inverseValue
    inverseAddValue := by simpa only [words_view] using c.inverseAddValue
    inverseNegateValue := by simpa only [words_view] using c.inverseNegateValue
    squarePoolValue := fun op => by simpa only [words_view] using c.squarePoolValue op
    mulPoolValue := by simpa only [words_view] using c.mulPoolValue
    mulPoolInverse := by simpa only [view_mem, restricted_read64] using c.mulPoolInverse
    squareValue := by simpa only [view_mem, readWords_view] using c.squareValue
    permissions := ?_ }
  · intro i
    apply code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    rw [(code_size base i).1]
    exact caller_region_contains_offset _ (c.validCode i) j (lt_of_lt_of_le hj (code_size base i).2)
  · rw [scope_view]
    exact c.noCodeWrite
  · rw [scope_view]
    exact c.noConstantWrite
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

def Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
  value : outputValue c.cpu out = reference (inputPoint c.cpu)
  canonical : Crypto.BlsFp6Mul.reduced (outputValue c.cpu out).1 ∧
    Crypto.BlsFp6Mul.reduced (outputValue c.cpu out).2
  decoded : (Crypto.BlsFp6Mul.toFp2 (outputValue c.cpu out).1,
    Crypto.BlsFp6Mul.toFp2 (outputValue c.cpu out).2) = (decode (inputPoint c.cpu)).toAffine
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def stackBound : Nat := stackBytes

def Scheduled {base : Address} (c : Invocation base) (env : Environment c)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
  (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem scheduled_fpcr {base : Address} (c : Invocation base) (env : Environment c)
    {events : List InstructionObservation} {out : State}
    (path : LinkedSchedule (imageAt base) env 0 c.cpu events out) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule path fpcr

private theorem output_agrees {base : Address} (c : Invocation base) {s t : State}
    (cells : SameCellsOn (scope base c.cpu).protected s.mem t.mem) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have part (i : Fin 2) :
      read (layout c.cpu) s.mem (.output i) = read (layout c.cpu) t.mem (.output i) := by
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (Operand.valid (valid_layout c) (.output i))
    intro p hit
    exact cells p (.inr (.inl (Operand.inside (valid_layout c) hit)))
  exact congrArg₂ Prod.mk (part 0) (part 1)

private theorem realize {base : Address} (c : Invocation base) (env : Environment c)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) (clip c).cpu events out)
    (result : SerialResult (clip c).toInvocation out) :
    ∃ actual, Scheduled c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  let small := clip c
  have start : small.cpu = view (scope base c.cpu) c.cpu := rfl
  have owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa only [show (clip c).cpu = small.cpu from rfl, start, scope_view] using
      native.borrowed_accesses small.permissions
  obtain ⟨serial, full, endpoint, frame⟩ := restore_linked_path native c.cpu start
  obtain ⟨actual, scheduled, cpu, cells⟩ := full.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have source : inputPoint (clip c).cpu = inputPoint c.cpu := input_view _ _
  have target : outputValue (clip c).cpu out = outputValue c.cpu serial := by
    rw [endpoint]
    unfold outputValue read
    simp only [show (clip c).cpu = view (scope base c.cpu) c.cpu from rfl, layout, ARM64.frame, view_reg, view_sp, fp2_view]
  have entryProjection : CPUProjection small.cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection out = CPUProjection actual := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu small.cpu out actual entryProjection endProjection result.abi
  have value : outputValue c.cpu actual = reference (inputPoint c.cpu) := by
    rw [← output_agrees c cells, ← target, result.value, source]
  refine ⟨actual, ⟨scheduled, scheduled_fpcr c env scheduled, serial, full, frame⟩,
    ⟨value, value.symm ▸ reference_canonical _, value.symm ▸ reference_decoded _, ?_, ?_, abi, ?_, ?_⟩, owned⟩
  · have same : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (q : State) => q.readReg64 .x0) endProjection
    exact same.symm.trans result.status
  · exact (congrArg State.pc endProjection).symm.trans result.returns
  · exact (congrArg State.status endProjection).symm.trans result.live
  · exact fun p held stack output => (cells p held).symm.trans (frame p (fun h => h.elim output stack))

private theorem paired {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ outS outT events, events.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) (clip c).cpu events outS ∧
      LinkedExecution (imageAt base) (clip d).cpu events outT ∧
      SerialResult (clip c).toInvocation outS ∧ SerialResult (clip d).toInvocation outT :=
  ARM64.paired (clip c).toInvocation (clip d).toInvocation ⟨same.sp, same.input, same.output, same.lr⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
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
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_g2_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, walk, _, result, _⟩ := paired c c ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, history, outcome, touches⟩ := realize c env walk result
    exact ⟨out, events, history, limit, outcome,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ touches event seen⟩
  · intro base c d envC envD same profile
    obtain ⟨_, _, events, _, left, right, resultC, resultD⟩ := paired c d same
    obtain ⟨outC, historyC, _, _⟩ := realize c envC left resultC
    obtain ⟨outD, historyD, _, _⟩ := realize d envD right resultD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨historyC, rfl⟩, ⟨historyD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

end bls_g2_affine
end Crypto.BlsG2Affine.ARM64.Ambient
