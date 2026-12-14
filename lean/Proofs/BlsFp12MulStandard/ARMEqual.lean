import Proofs.BlsFp12MulStandard.ARMPaired
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul (values fp6_bytes_agree)

def ClosedInvocation.Environment {base : Address} (c : ClosedInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : ClosedInvocation base) (out : State) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu) (otherValue c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬((layout c.cpu).region .result).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem projected_output {base : Address} (c : Invocation base) {s t : State}
    (agrees : SameCellsOn (scope base c.cpu).protected s.mem t.mem) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have part (i : Fin 2) : coefficients (layout c.cpu) s.mem .result i =
      coefficients (layout c.cpu) t.mem .result i := by
    unfold coefficients
    apply fp6_bytes_agree _ _ (field_valid (valid_layout c) .result i)
    intro p hit
    exact agrees p (.inr (.inl (field_inside (valid_layout c) .result i p hit)))
  have low := part 0
  have high := part 1
  unfold coefficients Layout.address at low high
  rw [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] at low
  change Crypto.BlsFp6Neg.readFp6 s.mem (((layout c.cpu).base .result) + 288#64) =
    Crypto.BlsFp6Neg.readFp6 t.mem (((layout c.cpu).base .result) + 288#64) at high
  unfold outputValue values
  rw [low, high]

theorem realize {base : Address} (c : ClosedInvocation base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events s)
    (result : SerialResult c.toInvocation s) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨out, scheduled, cpu, memory⟩ := walk.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have value := projected_output c.toInvocation memory
  have abi := modeled_abi_of_projection c.cpu c.cpu s out rfl cpu result.abi
  refine ⟨out, scheduled, ⟨value.symm.trans result.value, ?_, ?_, abi, ?_, ?_⟩,
    walk.borrowed_accesses c.permissions⟩
  · have same : s.readReg64 .x0 = out.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (q : State) => q.readReg64 .x0) cpu
    exact same.symm.trans result.status
  · exact (congrArg State.pc cpu).symm.trans result.returns
  · exact (congrArg State.status cpu).symm.trans result.live
  · intro p borrowed awayStack awayOut
    exact (memory p borrowed).symm.trans (result.outside p awayOut awayStack)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := ClosedInvocation
  Environment := ClosedInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_fp12_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, walk, _, result, _⟩ :=
      paired c.toInvocation c.toInvocation ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, history, outcome, touches⟩ := realize c env walk result
    exact ⟨out, events, history, limit, outcome,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ touches event seen⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, left, right, resultC, resultD⟩ :=
      paired c.toInvocation d.toInvocation same
    obtain ⟨outC, historyC, _, _⟩ := realize c envC left resultC
    obtain ⟨outD, historyD, _, _⟩ := realize d envD right resultD
    exact ⟨outC, outD, events, events.length, ⟨historyC, rfl⟩, ⟨historyD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp12_mul

end Crypto.BlsFp12MulStandard.ARM64
