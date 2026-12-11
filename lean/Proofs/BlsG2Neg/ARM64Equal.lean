import Proofs.BlsG2Neg.ARM64Trace
import Proofs.BlsG2Neg.ARM64Path
import Proofs.BlsG2Neg.ARM64Result

namespace Crypto.BlsG2Neg.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt out.mem (outputAddress c.cpu))
  statusCode : out.readReg64 .x0 = 0#64
  ethlib : EthLibResult (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt out.mem (outputAddress c.cpu))
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : samePlatform c.cpu out
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem point_equal_on {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (cells : SameCellsOn (scope base c.cpu).protected m n) :
    pointAt m (outputAddress c.cpu) = pointAt n (outputAddress c.cpu) := by
  have words (i : Fin 3) :=
    coefficients_from_cells (m := m) (n := n) (coordinate_valid c.outputValid i)
      (fun p h => cells p (Or.inr (Or.inl (coordinate_inside c.outputValid i h))))
  unfold pointAt
  rw [words 0, words 1, words 2]

private theorem result_transport {base : Word} {c : Invocation base} {serial out : Arm64.State}
    (state : CPUProjection serial = CPUProjection out)
    (memory : SameCellsOn (scope base c.cpu).protected serial.mem out.mem)
    (result : Result c serial) : Result c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) state).symm
  refine ⟨?_, (register .x0).trans result.statusCode, ?_,
    (congrArg Arm64.State.pc state).symm.trans result.returns,
    (congrArg Arm64.State.sp state).symm.trans result.stack,
    (congrArg Arm64.State.status state).symm.trans result.live,
    fun i => (register _).trans (result.saved i), ?_, ?_⟩
  · rw [← point_equal_on memory]
    exact result.value
  · rw [← point_equal_on memory]
    exact result.ethlib
  · exact ⟨(congrArg Arm64.State.vregs state).symm.trans result.platform.1,
      (congrArg Arm64.State.fpsr state).symm.trans result.platform.2.1,
      (congrArg Arm64.State.tpidrEl0 state).symm.trans result.platform.2.2.1,
      (register .x18).trans result.platform.2.2.2⟩
  · exact fun p held outside => (memory p held).symm.trans (result.unchanged p held outside)

set_option maxRecDepth 8192 in
private theorem serial_result {base : Word} (c : Invocation base) (start : Prepared c)
    (returned : Fp2Returned c) (finished : SerialResult c) : Result c (complete c.cpu) := by
  have value := serial_value start returned finished
  have status : (complete c.cpu).readReg64 .x0 = 0#64 := by
    have frame := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0) afterCall (afterFp2 c.cpu) (by decide +kernel)
    exact (frame.regs 0#5 (by decide)).trans returned.status
  exact ⟨value, status, result_eq_ethlib c.inputPoint value, finished.link, finished.sp, finished.live, finished.saved,
    serial_platform base c.cpu start.pc, fun p _ outside => serial_frame_bytes start returned finished p outside⟩

private theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (replay : Path c a b d) :
    (a ++ [instructionObservation call (prepared c.cpu)] ++ b ++ d).length ≤ 107 := by
  simp only [List.length_append, List.length_singleton, replay.first.event_count,
    replay.middle.event_count, replay.last.event_count]
  decide +kernel

def SamePublic {base : Word} (a b : Invocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ inputAddress a.cpu = inputAddress b.cpu ∧ outputAddress a.cpu = outputAddress b.cpu ∧
    a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List InstructionObservation} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ [instructionObservation call (prepared a.cpu)] ++ a₁ ++ a₂ =
      b₀ ++ [instructionObservation call (prepared b.cpu)] ++ b₁ ++ b₂ := by
  obtain ⟨stack, source, destination, link⟩ := same
  have pa := prepared_call a
  have pb := prepared_call b
  have ca := prepare_callee a pa
  have cb := prepare_callee b pb
  have fa := fp2_returned a ca
  have fb := fp2_returned b cb
  have stackRegionSame : (frameRegion a.cpu).base = (frameRegion b.cpu).base := by simp [frameRegion, stack]
  have head : a₀ = b₀ := by
    rw [replay_observes left.first, replay_observes right.first, prefix_events a pa, prefix_events b pb,
      stack, source, destination]
  have body : a₁ = b₁ := by
    apply Crypto.BlsFp2NegStandard.ARM64.public_trace left.middle right.middle
    refine ⟨ca.pc.trans cb.pc.symm, ca.sp.trans (stackRegionSame.trans cb.sp.symm), ?_⟩
    intro r member
    simp [Crypto.BlsFpNeg.ARM64.publicArgs] at member
    rcases member with rfl | rfl | rfl
    · exact ca.source.trans ((congrArg (fun p => coordinate p 1) source).trans cb.source.symm)
    · exact ca.destination.trans ((congrArg (fun p => coordinate p 1) destination).trans cb.destination.symm)
    · exact ca.link.trans cb.link.symm
  have edge : instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) :=
    call_observation_public _ (pa.pc.trans pb.pc.symm) (pa.sp.trans (stackRegionSame.trans pb.sp.symm))
  have tail : a₂ = b₂ := by
    rw [replay_observes left.last, replay_observes right.last, suffix_events a pa fa, suffix_events b pb fb,
      stackRegionSame, link]
  rw [head, body, edge, tail]

open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure AmbientInvocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperImage : (Image.wrapper.program base).CodeLoaded cpu.mem
  fpImage : (Image.callee.program base).CodeLoaded cpu.mem
  inputValid : (pointRegion (inputAddress cpu)).Valid
  outputValid : (pointRegion (outputAddress cpu)).Valid
  frameValid : (frameRegion cpu).Valid
  wrapperValid : (wrapperRegion base).Valid
  fpValid : (fpCode base).Valid
  modulusValid : (fpModulus base).Valid
  stackAligned : cpu.spAligned = true
  frameAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputAddress cpu).toNat % 8 = 0
  outputAligned : (outputAddress cpu).toNat % 8 = 0
  inputPoint : Valid (pointAt cpu.mem (inputAddress cpu))
  pointsDisjoint : (pointRegion (inputAddress cpu)).Disjoint (pointRegion (outputAddress cpu))
  frameInput : (frameRegion cpu).Disjoint (pointRegion (inputAddress cpu))
  frameOutput : (frameRegion cpu).Disjoint (pointRegion (outputAddress cpu))
  frameWrapper : (frameRegion cpu).Disjoint (wrapperRegion base)
  frameFp : (frameRegion cpu).Disjoint (fpCode base)
  frameModulus : (frameRegion cpu).Disjoint (fpModulus base)
  outputWrapper : (pointRegion (outputAddress cpu)).Disjoint (wrapperRegion base)
  outputFp : (pointRegion (outputAddress cpu)).Disjoint (fpCode base)
  outputModulus : (pointRegion (outputAddress cpu)).Disjoint (fpModulus base)
  readInput : ∀ p, (pointRegion (inputAddress cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (pointRegion (outputAddress cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readModulus : ∀ p, (fpModulus base).Contains p → cpu.mem.canRead p 1 = true
  modulus : readWords cpu.mem (fpModulus base).base = modulusWords

def AmbientInvocation.Environment {base : Word} (c : AmbientInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

private theorem pointAt_view (sc : BorrowScope) (cpu : Arm64.State) (address : Word) :
    pointAt (view sc cpu).mem address = pointAt cpu.mem address := by
  simp only [pointAt, view_mem, Crypto.BlsFp2Neg.ARM64.readCoefficients, readWords, restricted_read64]

set_option maxRecDepth 32768 in
private noncomputable def clipped {base : Word} (c : AmbientInvocation base) : Invocation base where
  cpu := view (scope base c.cpu) c.cpu
  wrapperImage := code_view c.wrapperImage
    (fun i inside => .inl (.inl (caller_region_contains_offset _ c.wrapperValid i inside)))
  fpImage := code_view c.fpImage
    (fun i inside => .inl (.inr (.inl (caller_region_contains_offset _ c.fpValid i inside))))
  inputPoint := by simpa only [inputAddress, view_reg, pointAt_view] using c.inputPoint
  modulus := by simpa only [view_mem, readWords, restricted_read64] using c.modulus
  readInput := fun p h => restrict_byte_read
    (.inl (.inr (.inr (.inr ⟨h, fun hit => c.pointsDisjoint p ⟨h, hit⟩⟩)))) (c.readInput p h)
  readFrame := fun p h => restrict_byte_read (.inr (.inr h)) (c.readFrame p h)
  readModulus := fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readModulus p h)
  writeOutput := fun p h => restrict_byte_write (.inl h) (c.writeOutput p h)
  writeFrame := fun p h => restrict_byte_write (.inr h) (c.writeFrame p h)
  permissions := view_scoped _ _
  pc := c.pc
  live := c.live
  inputValid := c.inputValid
  outputValid := c.outputValid
  frameValid := c.frameValid
  wrapperValid := c.wrapperValid
  fpValid := c.fpValid
  modulusValid := c.modulusValid
  stackAligned := c.stackAligned
  frameAligned := c.frameAligned
  returnAligned := c.returnAligned
  inputAligned := c.inputAligned
  outputAligned := c.outputAligned
  pointsDisjoint := c.pointsDisjoint
  frameInput := c.frameInput
  frameOutput := c.frameOutput
  frameWrapper := c.frameWrapper
  frameFp := c.frameFp
  frameModulus := c.frameModulus
  outputWrapper := c.outputWrapper
  outputFp := c.outputFp
  outputModulus := c.outputModulus

structure AmbientResult {base : Word} (c : AmbientInvocation base) (out : Arm64.State) : Prop where
  value : Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt out.mem (outputAddress c.cpu))
  statusCode : out.readReg64 .x0 = 0#64
  ethlib : EthLibResult (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt out.mem (outputAddress c.cpu))
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : samePlatform c.cpu out
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p


def linkedImage (base : Word) : Image → Arm64.Program := fun i => i.program base

private theorem to_owned_path {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution base s events out) :
    Crypto.ARM64.Linked.LinkedExecution (linkedImage base) s events out := by
  induction run with
  | nil s live => exact .nil s live
  | step admitted live site fetched _ ih =>
    cases admitted with
    | localStep allowed => exact .step (.localStep allowed) live site fetched ih
    | call offset => exact .step (.call offset) live site fetched ih

def AmbientSchedule {base : Word} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List InstructionObservation) (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (linkedImage base) env 0 c.cpu seen out ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (linkedImage base) c.cpu seen serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem ambient_call {base : Word} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out a b d,
      Path (clipped c) a b d ∧
      let events := a ++ [instructionObservation call (prepared (clipped c).cpu)] ++ b ++ d
      AmbientSchedule c env events out ∧ events.length ≤ 107 ∧ AmbientResult c out ∧
        ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  let v := clipped c
  have start := prepared_call v
  have ready := prepare_callee v start
  have returned := fp2_returned v ready
  have finished := serial_frame start returned
  obtain ⟨a, b, d, replay⟩ := actual_path v start ready returned finished
  have access := replay.linked.borrowed_accesses v.permissions
  obtain ⟨serial, actual, projected, frame⟩ := restore_linked_path (to_owned_path replay.linked) c.cpu rfl
  obtain ⟨out, scheduled, state, cells⟩ := actual.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  let viewed := view (scope base c.cpu) out
  have final : CPUProjection (complete v.cpu) = CPUProjection viewed := by
    rw [projected]
    exact state
  have held : SameCellsOn (scope base v.cpu).protected (complete v.cpu).mem viewed.mem := by
    intro addr owned
    have bytes := cells addr owned
    rw [projected, view_mem, show viewed.mem = _ from view_mem _ _]
    simp only [Crypto.BlsFp6Mul.RISCV64.restrictMem]
    rw [bytes]
  have result := result_transport final held (serial_result v start returned finished)
  refine ⟨out, a, b, d, replay, ⟨scheduled, serial, actual, frame⟩, trace_bound replay, ?_, access⟩
  refine ⟨?_, result.statusCode, ?_, result.returns, result.stack, result.live, result.saved, result.platform, ?_⟩
  · simpa only [v, clipped, viewed, inputAddress, outputAddress, view_reg, pointAt_view] using result.value
  · simpa only [v, clipped, viewed, inputAddress, outputAddress, view_reg, pointAt_view] using result.ethlib
  · exact fun p owned outside => (cells p owned).symm.trans (frame p outside)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := AmbientResult
  stepBound := fun _ => 107
  scheduled := fun c env seen out => AmbientSchedule c env seen out
  costed := fun c env profile seen out cost =>
    AmbientSchedule c env seen out ∧ cost = (seen.map profile).sum
  samePublic a b := a.cpu.sp = b.cpu.sp ∧ inputAddress a.cpu = inputAddress b.cpu ∧
    outputAddress a.cpu = outputAddress b.cpu ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

namespace bls_g2_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := ambient_call c env
    exact ⟨out, _, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, left1, left2, left3, left, runA, _, _, _⟩ := ambient_call a envA
    obtain ⟨outB, right1, right2, right3, right, runB, _, _, _⟩ := ambient_call b envB
    have equalEvents := public_trace (a := clipped a) (b := clipped b) same left right
    rw [← equalEvents] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal
end bls_g2_neg
end Crypto.BlsG2Neg.ARM64
