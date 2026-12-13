import Proofs.BlsFp2Inverse.ARMPaired
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp2Inverse.ARMClipped
import Proofs.BlsFp2Inverse.ARMFPCR

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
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

def Executed {base : Address} (c : Invocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)

private theorem clipped_input {base : Address} (c : Invocation base) :
    inputValue (clipped c).cpu = inputValue c.cpu := by
  simp only [inputValue, clipped, view_layout, coeffs_view]

private theorem clipped_public {base : Address} {c d : Invocation base}
    (same : SamePublic c.cpu d.cpu) : SamePublic (clipped c).cpu (clipped d).cpu := by
  exact ⟨same.sp, same.input, same.output, same.link⟩

set_option maxHeartbeats 3000000 in
theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) (clipped c).cpu events out) (result : SerialResult (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  have start : (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl
  have accesses := native.borrowed_accesses (by rw [start]; exact view_scoped _ _)
  obtain ⟨serial, path, restored, frame⟩ := restore_linked_path native c.cpu start
  obtain ⟨actual, scheduled, cpu, memory⟩ := path.scheduled_owned env accesses 0 c.cpu rfl (fun _ _ => rfl)
  have output := projected_output c memory
  have projected : CPUProjection out = CPUProjection actual := by
    rw [restored]
    exact cpu
  have serialValue : outputValue c.cpu serial = reference (inputValue c.cpu) := by
    have value := result.value
    change outputValue (clipped c).cpu out = reference (inputValue (clipped c).cpu) at value
    rw [clipped_input c, restored] at value
    change (Crypto.BlsFp2Mul.coeffs (view (scope base c.cpu) serial).mem
      (layout c.cpu).output).values = _ at value
    rw [coeffs_view] at value
    exact value
  have abi := modeled_abi_of_projection c.cpu (clipped c).cpu out actual rfl projected result.abi
  refine ⟨actual, ⟨scheduled, scheduledFPCR scheduled, serial, path, frame⟩,
    ⟨output.symm.trans serialValue, ?_, ?_, abi, ?_, ?_⟩, accesses⟩
  · have same : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (s : State) => s.readReg64 .x0) projected
    exact same.symm.trans result.code
  · exact (congrArg State.pc projected).symm.trans result.returns
  · intro p held stack outside
    exact (memory p held).symm.trans (frame p (fun hit => hit.elim outside stack))
  · exact (congrArg State.status projected).symm.trans result.live

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Executed
  costed := fun {base} c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_fp2_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, walk, _, result, _⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, outcome, accesses⟩ := realize c env walk result
    exact ⟨out, events, scheduled, limit, outcome,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ accesses event seen⟩
  · intro base c d envC envD same profile
    obtain ⟨_, _, events, _, left, right, resultC, resultD⟩ := paired (clipped c) (clipped d) (clipped_public same)
    obtain ⟨outC, schedC, _, _⟩ := realize c envC left resultC
    obtain ⟨outD, schedD, _, _⟩ := realize d envD right resultD
    exact ⟨outC, outD, events, events.length, ⟨schedC, rfl⟩, ⟨schedD, rfl⟩⟩

  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_inverse
end Crypto.BlsFp2Inverse.ARM64
