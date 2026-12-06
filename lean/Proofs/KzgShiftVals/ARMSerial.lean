import Proofs.KzgShiftVals.ARMPlatform
import Proofs.ARM64.ImportedScheduledGuarantees

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu c.n) (fun _ => True)

def instructionBound (n : Nat) : Nat := 448 * n + 29

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  values : ∀ i < c.n, (readLimbs out.mem (scalarArea c i).base).value = expectedResidue c i
  pc : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem serial {base : Word} (c : Invocation base) :
    ∃ trace out, trace.length = instructionBound c.n ∧
      LinkedExecution (imageAt base) c.cpu trace out ∧ Result c out := by
  obtain ⟨head, headSize, entered, first⟩ := starting_loop c
  obtain ⟨body, stop, loopSize, iterations, final⟩ := run_loop first
  obtain ⟨tail, ret⟩ := finish_linked final
  have path := (entered.append iterations).append ret.path
  refine ⟨_, returned stop, ?_, path, ⟨?_, ret.pc, complete_abi c path ret, ret.live, ?_⟩⟩
  · simp only [List.length_append, headSize, loopSize, Nat.sub_zero, ret.cost, instructionBound]
    omega
  · rw [ret.memory]
    exact final.valuesDone
  · intro p _ outside
    rw [ret.memory]
    exact final.memory.untouched p outside

theorem realize {base : Word} (c : Invocation base) (env : c.Environment)
    {trace : List InstructionObservation} {out : State}
    (path : LinkedExecution (imageAt base) c.cpu trace out) (result : Result c out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu trace actual ∧ Result c actual ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu c.n) (observedAccessEvent e) := by
  obtain ⟨actual, scheduled, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have abi := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu result.abi
  refine ⟨actual, scheduled,
    ⟨?_, (congrArg State.pc cpu).symm.trans result.pc, abi, (congrArg State.status cpu).symm.trans result.live, ?_⟩,
    path.borrowed_accesses c.permissions⟩
  · intro i fit
    have agree := read_unchanged (scalar_valid c fit) (by change 32 ≤ 32; decide)
      (fun p inside => (memory p (.inr (.inr (scalar_inside c fit p inside)))).symm)
    exact (congrArg Crypto.P256.ModAdd.Words.value agree).trans (result.values i fit)
  · intro p held outside
    exact (memory p held).symm.trans (result.frame p held outside)

end Crypto.Kzg.ShiftVals.ARM64
