import Proofs.BlsFp2Inverse.ARMPaired
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg (Words)

def ClosedInvocation.Environment {base : Address} (c : ClosedInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : ClosedInvocation base) (out : State) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  code : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea (layout c.cpu)).Contains p → out.mem.cells p = c.cpu.mem.cells p
  live : out.status = .Running

private theorem projected_output {base : Address} (c : Invocation base) {serial actual : State}
    (same : SameCellsOn (scope base c.cpu).protected serial.mem actual.mem) :
    outputValue c.cpu serial = outputValue c.cpu actual := by
  have field (offset : Nat) (member : (Slot.output offset).tracked) :
      Crypto.BlsFpNeg.ARM64.readWords serial.mem ((layout c.cpu).output + BitVec.ofNat 64 offset) =
      Crypto.BlsFpNeg.ARM64.readWords actual.mem ((layout c.cpu).output + BitVec.ofNat 64 offset) := by
    let slot := (Slot.output offset).area (layout c.cpu)
    have shape : slot = fieldRegion ((layout c.cpu).output + BitVec.ofNat 64 offset) := rfl
    apply read_field_agree _ (shape ▸ slot_valid (valid_layout c) _ member)
    intro p hit
    have inside : slot.Contains p := shape.symm ▸ hit
    exact same p (.inr (.inl (slot_inside (valid_layout c) (.output offset) member p inside)))
  have lo := field 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at lo
  have hi := field 48 (by decide)
  change (Crypto.BlsFpNeg.ARM64.readWords serial.mem (layout c.cpu).output |>.value,
    Crypto.BlsFpNeg.ARM64.readWords serial.mem ((layout c.cpu).output + 48#64) |>.value) = _
  rw [lo, hi]
  rfl

set_option maxHeartbeats 1200000 in
theorem realize {base : Address} (c : ClosedInvocation base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) c.cpu events out) (result : SerialResult c.toInvocation out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨actual, scheduled, cpu, memory⟩ := native.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have output := projected_output c.toInvocation memory
  have abi := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu result.abi
  refine ⟨actual, scheduled, ⟨output.symm.trans result.value, ?_, ?_, abi, ?_, ?_⟩,
    native.borrowed_accesses c.permissions⟩
  · have same : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (s : State) => s.readReg64 .x0) cpu
    exact same.symm.trans result.code
  · exact (congrArg State.pc cpu).symm.trans result.returns
  · intro p held stack outside
    exact (memory p held).symm.trans (result.frame p stack outside)
  · exact (congrArg State.status cpu).symm.trans result.live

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

namespace bls_fp2_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, walk, _, result, _⟩ := paired c.toInvocation c.toInvocation ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, outcome, accesses⟩ := realize c env walk result
    exact ⟨out, events, scheduled, limit, outcome,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ accesses event seen⟩
  · intro base c d envC envD same profile
    obtain ⟨_, _, events, _, left, right, resultC, resultD⟩ := paired c.toInvocation d.toInvocation same
    obtain ⟨outC, schedC, _, _⟩ := realize c envC left resultC
    obtain ⟨outD, schedD, _, _⟩ := realize d envD right resultD
    exact ⟨outC, outD, events, events.length, ⟨schedC, rfl⟩, ⟨schedD, rfl⟩⟩

  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_inverse
end Crypto.BlsFp2Inverse.ARM64
