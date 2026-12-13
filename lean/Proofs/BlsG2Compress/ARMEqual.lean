import Proofs.BlsG2Compress.ARMComplete
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgFrPow.ARMFPCR
import Proofs.BlsFp2SquareStandard.ARMClipped

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)

set_option maxRecDepth 25000
set_option maxHeartbeats 7300000

private theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, input, output, frame, view_reg, view_sp]

private theorem point_view (sc : BorrowScope) (s : State) : point (view sc s) = point s := by
  unfold point Crypto.BlsFp6Neg.readFp6 Crypto.BlsFp6Neg.readFp2 input
  simp only [view_reg, view_mem, field_words_view]


open Crypto.BlsG2Affine.ARM64 (inverseBase squareBase codeArea)
private abbrev AffineInverseImage := Crypto.BlsFp2Inverse.ARM64.Image

private theorem inverse_extent (base : Address) (i : AffineInverseImage) :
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

private theorem wrapper_extent (base : Address) : (Crypto.BlsG2Affine.ARM64.imageAt base .wrapper).code.length = 260 := by
  change (Crypto.BlsG2Affine.ARM64.imageAt 0#64 .wrapper).code.length = 260
  decide +kernel

private theorem affine_size (base : Address) (i : Crypto.BlsG2Affine.ARM64.Image) :
    (Crypto.BlsG2Affine.ARM64.imageAt base i).base = (codeArea base i).base ∧
      (Crypto.BlsG2Affine.ARM64.imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl, Nat.le_of_eq (wrapper_extent base)⟩
  | multiply => exact ⟨rfl, Nat.le_of_eq (multiply_extent _)⟩
  | square i =>
    have extent := Crypto.BlsFp2SquareStandard.ARM64.program_extent (squareBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩
  | inverse i =>
    have extent := inverse_extent (inverseBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩

private theorem code_extent (base : Address) (i : Image) :
    (imageAt base i).base = (Image.area base i).base ∧
      (imageAt base i).code.length ≤ (Image.area base i).bytes := by
  cases i with
  | wrapper =>
    exact ⟨rfl, by change (imageAt 0#64 .wrapper).code.length ≤ 236; decide +kernel⟩
  | affine i => exact affine_size (Callee.affine.base base) i
  | toBytes i => exact ⟨field_image_base base i, Nat.le_of_eq (field_image_size base i)⟩
  | signBit i => exact ⟨sign_image_base base i, Nat.le_of_eq (sign_image_size base i)⟩

private theorem constants_view {base : Address} {s : State} (sc : BorrowScope)
    (a : AffineConstants base s) : AffineConstants base (view sc s) :=
  { a with
    squaredValue := by simpa only [view_mem, readWords_view] using a.squaredValue
    exponentValue := by simpa only [view_mem, field_words_view] using a.exponentValue
    oneValue := by simpa only [view_mem, field_words_view] using a.oneValue
    modulusValue := by simpa only [view_mem, field_words_view] using a.modulusValue
    inverseValue := by simpa only [view_mem, restricted_read64] using a.inverseValue
    mulPoolValue := by simpa only [view_mem, field_words_view] using a.mulPoolValue
    mulPoolInverse := by simpa only [view_mem, restricted_read64] using a.mulPoolInverse
    inverseAddValue := by simpa only [view_mem, field_words_view] using a.inverseAddValue
    inverseNegateValue := by simpa only [view_mem, field_words_view] using a.inverseNegateValue
    squarePoolValue := fun op => by simpa only [view_mem, field_words_view] using a.squarePoolValue op
    signPoolValue := by simpa only [view_mem, field_words_view] using a.signPoolValue
    signPoolInverse := by simpa only [view_mem, restricted_read64] using a.signPoolInverse }

private noncomputable def clip {base : Address} (c : Caller base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    c with
    cpu := view sc c.cpu
    noCodeWrite := fun p h => c.noCodeWrite p (scope_view base sc c.cpu ▸ h)
    noConstantWrite := fun p h => c.noConstantWrite p (scope_view base sc c.cpu ▸ h)
    loaded := ?_
    readInput := fun p h => field_read_view (.inl (.inr (.inr h))) (c.readInput p h)
    readOutput := fun p h => field_read_view (.inr (.inl h)) (c.readOutput p h)
    writeOutput := fun p h => field_write_view (.inl h) (c.writeOutput p h)
    readFrame := fun p h => field_read_view (.inr (.inr h)) (c.readFrame p h)
    writeFrame := fun p h => field_write_view (.inr h) (c.writeFrame p h)
    readConstants := fun p h => field_read_view (.inl (.inr (.inl h))) (c.readConstants p h)
    canonical := by rw [point_view]; exact c.canonical
    affineConstants := constants_view sc c.affineConstants
    permissions := ?_ }
  · intro i
    apply field_code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    rw [(code_extent base i).1]
    exact caller_region_contains_offset _ (c.validCode i) j (lt_of_lt_of_le hj (code_extent base i).2)
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

def Caller.Environment {base : Address} (c : Caller base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Caller base) (out : State) : Prop where
  bytes : outputBytes out.mem (output c.cpu).base = reference (point c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Address} (c : Caller base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
  (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
  ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem scheduled_fpcr {base : Address} (c : Caller base) (env : c.Environment)
    {events : List InstructionObservation} {out : State}
    (path : LinkedSchedule (imageAt base) env 0 c.cpu events out) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule path fpcr

private theorem realize {base : Address} (c : Caller base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (clip c).cpu events s)
    (result : SerialResult base (clip c).cpu s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  let small := clip c
  have start : small.cpu = view (scope base c.cpu) c.cpu := rfl
  have owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa only [show (clip c).cpu = small.cpu from rfl, start, scope_view] using
      path.borrowed_accesses small.permissions
  obtain ⟨serial, native, endpoint, frame⟩ := restore_linked_path path c.cpu start
  obtain ⟨out, scheduled, cpu, memory⟩ := native.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have serialBytes : outputBytes s.mem (output small.cpu).base = outputBytes serial.mem (output c.cpu).base := by
    rw [endpoint]
    change outputBytes (view (scope base c.cpu) serial).mem (output small.cpu).base = _
    simp only [start, output, view_reg, outputBytes, view_mem, restricted_read8]
  have bytes : outputBytes out.mem (output c.cpu).base = outputBytes serial.mem (output c.cpu).base := by
    apply Vector.ext
    intro i fits
    simp only [outputBytes, Vector.getElem_ofFn]
    let p := (output c.cpu).base + BitVec.ofNat 64 i
    have held : (output c.cpu).Contains p :=
      caller_region_contains_offset _ c.validOutput i (by exact fits)
    exact congrArg UInt8.ofBitVec (read8_of_cell p (memory p (.inr (.inl held))).symm)
  have entryProjection : CPUProjection small.cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu small.cpu s out entryProjection endProjection result.abi
  have status : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun state : State => state.readReg64 .x0) endProjection
  have value : outputBytes out.mem (output c.cpu).base = reference (point c.cpu) := by
    rw [bytes, ← serialBytes, result.value, start, point_view]
  refine ⟨out, ⟨scheduled, scheduled_fpcr c env scheduled, serial, native, frame⟩,
    ⟨value, status.symm.trans result.status, ?_, abi, ?_, ?_⟩, owned⟩
  · exact (congrArg State.pc endProjection).symm.trans result.returns
  · exact (congrArg State.status endProjection).symm.trans result.live
  · intro p held awayStack awayOutput
    exact (memory p held).symm.trans (frame p (fun h => h.elim awayOutput awayStack))

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := Result
  stepBound := fun _ => 2179 + Crypto.BlsG2Affine.ARM64.instructionBound
  scheduled := Scheduled
  costed := fun c env _ events out cost => Scheduled c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g2_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, limit, run, _, result, _⟩ := completed_pair (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, scheduled, limit, checked,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ allowed event hit⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, runA, runB, resultA, resultB⟩ := completed_pair (clip a) (clip b) ⟨same.stack, same.input, same.output, same.returnAddress⟩
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resultA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resultB
    exact ⟨outA, outB, events, events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal
#print axioms scheduled_fpcr

end bls_g2_compress
end Crypto.BlsG2Compress.ARM64
