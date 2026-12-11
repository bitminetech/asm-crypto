import Proofs.BlsG1Compress.ARMComplete
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Affine.ARM64

open Crypto.Baseline (Address)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem affine_code_size (base : Address) (i : Image) :
    (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  have wrapper_size : (Crypto.Poly1305.ARM64.routineImage arm64Instructions 0#64).code.length = 152 := by
    decide +kernel
  cases i with
  | wrapper =>
    simp only [imageAt, codeArea, Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt] at *
    exact Nat.le_of_eq wrapper_size
  | multiply =>
    simp only [imageAt, codeArea, Crypto.BlsFpMul.ARM64.StandardCall.imageRegion,
      Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage,
      Crypto.HMACSHA256.ARM64.programAt]
    exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.product_size
  | inverse i =>
    cases i
    · simp only [imageAt, codeArea, Crypto.BlsFpInverse.ARM64.Standard.imageAt,
        Crypto.BlsFpInverse.ARM64.Standard.codeArea, Crypto.Poly1305.ARM64.routineImage,
        Crypto.HMACSHA256.ARM64.programAt]
      exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.wrapper_size
    · simp only [imageAt, codeArea, Crypto.BlsFpInverse.ARM64.Standard.imageAt,
        Crypto.BlsFpInverse.ARM64.Standard.codeArea, Crypto.BlsFpPow.ARM64.Standard.wrapperArea,
        Crypto.BlsFpPow.ARM64.Standard.wrapperImage, Crypto.Poly1305.ARM64.routineImage,
        Crypto.HMACSHA256.ARM64.programAt]
      exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.power_size
    · simp only [imageAt, codeArea, Crypto.BlsFpInverse.ARM64.Standard.imageAt,
        Crypto.BlsFpInverse.ARM64.Standard.codeArea, Crypto.BlsFpMul.ARM64.StandardCall.imageRegion,
        Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage,
        Crypto.HMACSHA256.ARM64.programAt]
      exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.product_size

end Crypto.BlsG1Affine.ARM64

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped
  code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

private theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, input, output, frame, view_reg, view_sp]

private theorem point_view (sc : BorrowScope) (s : State) : point (view sc s) = point s := by
  simp only [point, input, view_reg, view_mem, field_words_view]

private theorem image_size (base : Address) (i : Image) :
    (imageAt base i).code.length ≤ (Image.area base i).bytes := by
  cases i with
  | wrapper => exact Nat.le_refl _
  | affine i => exact Crypto.BlsG1Affine.ARM64.affine_code_size _ _
  | toBytes i => exact Nat.le_of_eq (field_image_size _ _)
  | signBit i => exact Nat.le_of_eq (sign_image_size _ _)

private theorem image_base (base : Address) (i : Image) :
    (imageAt base i).base = (Image.area base i).base := by
  cases i with
  | wrapper => rfl
  | affine i => cases i with
    | wrapper => rfl
    | multiply => rfl
    | inverse j => cases j <;> rfl
  | toBytes i => exact field_image_base _ _
  | signBit i => exact sign_image_base _ _

private noncomputable def clip {base : Address} (c : Caller base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    atEntry := c.atEntry
    live := c.live
    alignedPC := c.alignedPC
    alignedSP := c.alignedSP
    alignedReturn := c.alignedReturn
    alignedInput := c.alignedInput
    alignedOutput := c.alignedOutput
    stackAvailable := c.stackAvailable
    validInput := c.validInput
    validOutput := c.validOutput
    validCode := c.validCode
    apart := c.apart
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    noCodeWrite := by rw [scope_view]; exact c.noCodeWrite
    noConstantWrite := by rw [scope_view]; exact c.noConstantWrite
    loaded := ?_
    readInput := fun p h => restrict_byte_read (.inl (.inr (.inr h))) (c.readInput p h)
    readOutput := fun p h => restrict_byte_read (.inr (.inl h)) (c.readOutput p h)
    writeOutput := fun p h => restrict_byte_write (.inl h) (c.writeOutput p h)
    readFrame := fun p h => restrict_byte_read (.inr (.inr h)) (c.readFrame p h)
    writeFrame := fun p h => restrict_byte_write (.inr h) (c.writeFrame p h)
    readConstants := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.readConstants p h)
    canonical := by rw [point_view]; exact c.canonical
    affineConstants := ?_
    signLiteralValid := c.signLiteralValid
    signLiteralAligned := c.signLiteralAligned
    signModulus := by simpa only [view_mem, field_words_view] using c.signModulus
    signInverse := by simpa only [view_mem, restricted_read64] using c.signInverse
    permissions := by rw [scope_view]; exact view_scoped sc c.cpu.mem }
  · intro i
    apply code_view (c.loaded i)
    intro j hj
    rw [image_base]
    exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode i) j (lt_of_lt_of_le hj (image_size base i))⟩)
  · have h := c.affineConstants
    exact ⟨h.exponentValid, h.exponentAligned, h.oneValid, h.modulusValid, h.modulusAligned,
      by simpa only [view_mem, field_words_view] using h.exponentValue,
      by simpa only [view_mem, field_words_view] using h.oneValue,
      by simpa only [view_mem, field_words_view] using h.modulusValue,
      by simpa only [view_mem, restricted_read64] using h.inverseValue⟩

def Caller.Environment {base : Address} (c : Caller base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Caller base) (out : State) : Prop where
  bytes : (readWords out.mem (output c.cpu).base).bytes = reference (point c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Address} (c : Caller base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem realize {base : Address} (c : Caller base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (clip c).cpu events s)
    (result : SerialResult base (clip c).cpu s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  let sc := scope base c.cpu
  have start : (clip c).cpu = view sc c.cpu := rfl
  have owned : ∀ event ∈ events, CallAccess sc (observedAccessEvent event) := by
    simpa only [start, scope_view] using path.borrowed_accesses (clip c).permissions
  obtain ⟨serial, full, endpoint, frame⟩ := restore_linked_path path c.cpu start
  obtain ⟨out, scheduled, cpu, memory⟩ := full.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have bytes : (readWords out.mem (output c.cpu).base).bytes = (readWords serial.mem (output c.cpu).base).bytes := by
    apply congrArg Crypto.BlsFpNeg.Words.bytes
    exact Crypto.BlsFp2Mul.read_field_agree _ c.validOutput fun p held => (memory p (.inr (.inl held))).symm
  have serialBytes : (readWords serial.mem (output c.cpu).base).bytes = reference (point c.cpu) := by
    simpa only [start, endpoint, output, view_reg, view_mem, field_words_view, point_view] using result.value
  have entryProjection : CPUProjection (clip c).cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu (clip c).cpu s out entryProjection endProjection result.abi
  have status : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun state : State => state.readReg64 .x0) endProjection
  refine ⟨out, ⟨scheduled, serial, full, frame⟩,
    ⟨bytes.trans serialBytes, status.symm.trans result.status, ?_, abi, ?_, ?_⟩, owned⟩
  · exact (congrArg State.pc endProjection).symm.trans result.returns
  · exact (congrArg State.status endProjection).symm.trans result.live
  · intro p held awayStack awayOutput
    exact (memory p held).symm.trans (frame p (fun hit => hit.elim awayOutput awayStack))

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := Result
  stepBound := fun _ => 1087 + Crypto.BlsG1Affine.ARM64.instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g1_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, limit, run, _, result, _⟩ := completed_pair (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, scheduled, limit, checked,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ allowed event hit⟩
  · intro base a b envA envB same profile
    have sameClip : SamePublic (clip a).cpu (clip b).cpu := by
      change SamePublic a.cpu b.cpu at same
      exact ⟨same.stack, same.input, same.output, same.returnAddress⟩
    obtain ⟨_, _, events, _, runA, runB, resultA, resultB⟩ := completed_pair (clip a) (clip b) sameClip
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resultA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resultB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal

end bls_g1_compress
end Crypto.BlsG1Compress.ARM64
