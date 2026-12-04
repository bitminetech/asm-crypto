import Proofs.BlsG1Neg.ARM64Trace

namespace Crypto.BlsG1Neg.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (inputAddress c.cpu)) (pointAt out.mem (outputAddress c.cpu))
  status : out.readReg64 .x0 = 0#64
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
    words_from_cells (m := m) (n := n) (coordinate_valid c.outputValid i)
      (fun p h => cells p (Or.inr (Or.inl (coordinate_inside c.outputValid i h))))
  unfold pointAt
  rw [words 0, words 1, words 2]

private theorem result_transport {base : Word} {c : Invocation base} {serial out : Arm64.State}
    (state : CPUProjection serial = CPUProjection out)
    (memory : SameCellsOn (scope base c.cpu).protected serial.mem out.mem)
    (result : Result c serial) : Result c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) state).symm
  refine ⟨?_, (register .x0).trans result.status,
    (congrArg Arm64.State.pc state).symm.trans result.returns,
    (congrArg Arm64.State.sp state).symm.trans result.stack,
    (congrArg Arm64.State.status state).symm.trans result.live,
    fun i => (register _).trans (result.saved i), ?_, ?_⟩
  · rw [← point_equal_on memory]
    exact result.value
  · exact ⟨(congrArg Arm64.State.vregs state).symm.trans result.platform.1,
      (congrArg Arm64.State.fpsr state).symm.trans result.platform.2.1,
      (congrArg Arm64.State.tpidrEl0 state).symm.trans result.platform.2.2.1,
      (register .x18).trans result.platform.2.2.2⟩
  · exact fun p held outside => (memory p held).symm.trans (result.unchanged p held outside)

set_option maxRecDepth 8192 in
private theorem serial_result {base : Word} (c : Invocation base) (start : Prepared c)
    (returned : FpReturned c) (finished : SerialResult c) : Result c (complete c.cpu) :=
  ⟨serial_value start returned finished, finished.status, finished.link, finished.sp, finished.live, finished.saved,
    serial_platform base c.cpu start.pc, fun p _ outside => serial_frame_bytes start returned finished p outside⟩

private theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (replay : Path c a b d) :
    (a ++ [instructionObservation call (prepared c.cpu)] ++ b ++ d).length ≤ 66 := by
  simp only [List.length_append, List.length_singleton, replay.first.event_count,
    replay.middle.event_count, replay.last.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out early callee suffix,
      Path c early callee suffix ∧
      let events := early ++ [instructionObservation call (prepared c.cpu)] ++ callee ++ suffix
      LinkedSchedule base env 0 c.cpu events out ∧ events.length ≤ 66 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  have start := prepared_call c
  have ready := prepare_callee c start
  have returned := fp_returned c ready
  have finished := serial_frame start returned
  obtain ⟨a, b, d, replay⟩ := actual_path c start ready returned finished
  obtain ⟨out, scheduled, state, memory⟩ := replay.linked.scheduled env c.permissions 0 c.cpu rfl
    (fun _ _ => rfl)
  exact ⟨out, a, b, d, replay, scheduled, trace_bound replay,
    result_transport state memory (serial_result c start returned finished),
    replay.linked.borrowed_accesses c.permissions⟩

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
  have fa := fp_returned a ca
  have fb := fp_returned b cb
  have stackRegionSame : (frameRegion a.cpu).base = (frameRegion b.cpu).base := by simp [frameRegion, stack]
  have head : a₀ = b₀ := by
    rw [replay_observes left.first, replay_observes right.first, prefix_events a pa, prefix_events b pb,
      stack, source, destination]
  have body : a₁ = b₁ := by
    apply Crypto.BlsFpNeg.ARM64.public_trace (base := calleeBase base) left.middle right.middle
    refine ⟨ca.pc.trans cb.pc.symm, ca.sp.trans (stackRegionSame.trans cb.sp.symm), ?_⟩
    intro r member
    simp [Crypto.BlsFpNeg.ARM64.publicArgs] at member
    rcases member with rfl | rfl | rfl
    · exact ca.destination.trans ((congrArg (fun p => coordinate p 1) destination).trans cb.destination.symm)
    · exact ca.source.trans ((congrArg (fun p => coordinate p 1) source).trans cb.source.symm)
    · exact ca.link.trans cb.link.symm
  have edge : instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) :=
    call_observation_public _ (pa.pc.trans pb.pc.symm) (pa.sp.trans (stackRegionSame.trans pb.sp.symm))
  have tail : a₂ = b₂ := by
    rw [replay_observes left.last, replay_observes right.last, suffix_events a pa fa, suffix_events b pb fb,
      stackRegionSame, link]
  rw [head, body, edge, tail]

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 66
  scheduled := fun {base} c env seen out => LinkedSchedule base env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule base env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_g1_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, left1, left2, left3, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, right1, right2, right3, right, runB, _, _, _⟩ := run_call b envB
    have equalEvents := public_trace same left right
    rw [← equalEvents] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal
end bls_g1_neg
end Crypto.BlsG1Neg.ARM64
