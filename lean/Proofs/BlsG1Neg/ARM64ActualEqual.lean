import Proofs.BlsG1Neg.ARM64ActualTrace
import Proofs.BlsFpNeg.ARM64StandardActualTrace
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (Word replay_observes)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

def SamePublic {base : Word} (a b : Invocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
    a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List InstructionObservation} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ [instructionObservation call (prepared a.cpu)] ++ a₁ ++ a₂ =
      b₀ ++ [instructionObservation call (prepared b.cpu)] ++ b₁ ++ b₂ := by
  obtain ⟨stack, source, destination, link⟩ := same
  have pa := prefix_effect a.cpu a.prefixGrants
  have pb := prefix_effect b.cpu b.prefixGrants
  have ca := call_outcome base a.cpu a.pc a.prefixGrants
  have cb := call_outcome base b.cpu b.pc b.prefixGrants
  have head : a₀ = b₀ := by
    rw [replay_observes left.first, replay_observes right.first, prefix_events a, prefix_events b,
      stack, source, destination]
  have body : a₁ = b₁ := by
    apply Crypto.BlsFpNeg.ARM64.Standard.Actual.public_trace (base := childBase base) left.middle right.middle
    refine ⟨ca.pc.trans cb.pc.symm, ca.stack.trans ((congrArg (fun sp => sp - 144#64) stack).trans cb.stack.symm), ?_⟩
    intro r member
    simp [Crypto.BlsFpNeg.ARM64.StandardTrace.publicArgsFor] at member
    rcases member with rfl | rfl | rfl
    · exact ca.source.trans ((congrArg (fun sp => sp - 144#64) stack).trans cb.source.symm)
    · exact ca.destination.trans ((congrArg (fun p => p + 48#64) destination).trans cb.destination.symm)
    · exact ca.link.trans cb.link.symm
  have edge : instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) :=
    call_observation_public _ (pa.pc.trans ((congrArg (fun pc => pc + 144#64) (a.pc.trans b.pc.symm)).trans pb.pc.symm))
      (pa.stack.trans ((congrArg (fun sp => sp - 144#64) stack).trans pb.stack.symm))
  have tail : a₂ = b₂ := by
    rw [replay_observes left.last, replay_observes right.last, suffix_events a, suffix_events b, stack, link]
  rw [head, body, edge, tail]

open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

set_option maxRecDepth 8192 in
private noncomputable def clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine { c with
    cpu := view sc c.cpu
    wrapperImage := ?_
    childImage := ?_
    stackAligned := ?_
    inputPoint := ?_
    readInput := ?_
    writeOutput := ?_
    readFrame := ?_
    writeFrame := ?_
    readModulus := ?_
    modulus := ?_ }
  · apply code_view c.wrapperImage
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ c.wrapperValid i (by
      change i < 184
      have size : (Crypto.Poly1305.ARM64.routineImage image base).code.length = 184 := by
        change (Crypto.Poly1305.ARM64.routineImage image 0).code.length = 184
        decide +kernel
      omega)))
  · apply code_view c.childImage
    intro i hi
    exact .inl (.inr (.inl (caller_region_contains_offset _ c.childValid i (by
      change i < 136
      have size : (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (childBase base)).code.length = 136 := by
        simp only [Crypto.BlsFpNeg.ARM64.Standard.Actual.image, Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel
      omega))))
  · exact c.stackAligned
  · simpa [pointAt, Crypto.BlsFpNeg.ARM64.readWords, Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords] using c.inputPoint
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr hp)))) (c.readInput p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (.inl hp) (c.writeOutput p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inr (.inr hp)) (c.readFrame p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (.inr hp) (c.writeFrame p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inl hp)))) (c.readModulus p hp)
  · simpa [Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords] using c.modulus

set_option maxRecDepth 8192 in
theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out early callee suffix,
      Path c early callee suffix ∧
      let events := early ++ [instructionObservation call (prepared c.cpu)] ++ callee ++ suffix
      LinkedSchedule base env 0 c.cpu events out ∧ events.length ≤ 80 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨a, b, d, replay⟩ := actual_path c
  -- The clipped replay certifies ownership. Execute the same events on the original state.
  let small := clipped c
  obtain ⟨_, _, _, privateReplay⟩ := actual_path small
  have same : SamePublic small c := by simp [SamePublic, small, clipped]
  have events := public_trace same privateReplay replay
  have perms : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base small.cpu) small.cpu.mem := by
    change Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base c.cpu)
      (view (scope base c.cpu) c.cpu).mem
    rw [view_mem]
    exact view_scoped _ _
  have owned := privateReplay.linked.borrowed_accesses perms
  rw [events] at owned
  obtain ⟨out, scheduled, state, memory⟩ := replay.linked.scheduled env owned 0 c.cpu rfl
    (fun _ _ => rfl)
  exact ⟨out, a, b, d, replay, scheduled, trace_bound replay,
    result_transport state memory (serial_result c), owned⟩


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
  stepBound := fun _ => 80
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
end Crypto.BlsG1Neg.ARM64Actual
