import Proofs.BlsG2Compress.ARMComplete
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (BorrowedNative)

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
  bytes : outputBytes out.mem (output c.cpu).base = reference (point c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu events s) (result : SerialResult base c.cpu s) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨out, scheduled, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have bytes : outputBytes out.mem (output c.cpu).base = outputBytes s.mem (output c.cpu).base := by
    apply Vector.ext
    intro i fits
    simp only [outputBytes, Vector.getElem_ofFn]
    let p := (output c.cpu).base + BitVec.ofNat 64 i
    have held : (output c.cpu).Contains p :=
      caller_region_contains_offset _ c.validOutput i (by exact fits)
    exact congrArg UInt8.ofBitVec (read8_of_cell p (memory p (.inr (.inl held))).symm)
  have abi := modeled_abi_of_projection c.cpu c.cpu s out rfl cpu result.abi
  have status : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun state : State => state.readReg64 .x0) cpu
  refine ⟨out, scheduled, ⟨bytes.trans result.value, status.symm.trans result.status, ?_, abi, ?_, ?_⟩,
    path.borrowed_accesses c.permissions⟩
  · exact (congrArg State.pc cpu).symm.trans result.returns
  · exact (congrArg State.status cpu).symm.trans result.live
  · intro p held awayStack awayOutput
    exact (memory p held).symm.trans (result.outside p awayStack awayOutput)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := Result
  stepBound := fun _ => 2131 + Crypto.BlsG2Affine.ARM64.instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g2_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, limit, run, _, result, _⟩ := completed_pair c c ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, scheduled, limit, checked,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ allowed event hit⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, runA, runB, resultA, resultB⟩ := completed_pair a b same
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resultA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resultB
    exact ⟨outA, outB, events, events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal

end bls_g2_compress
end Crypto.BlsG2Compress.ARM64
