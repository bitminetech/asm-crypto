import Proofs.BlsFpPow.ARMABI
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure ScheduledValue {base : Word} (c : Invocation base) (out : State) : Prop where
  value : (readWords out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(fullStack c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem realize_value {base : Word} (c : Invocation base) (env : c.Environment)
    {out : State} {observed : List InstructionObservation}
    (native : LinkedExecution (imageAt base) c.cpu observed out) (result : SerialResult c out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu observed actual ∧ ScheduledValue c actual ∧
      ∀ e ∈ observed, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨actual, scheduled, cpu, memory⟩ := native.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have destination :
      readWords out.mem (outputArea c.cpu).base = readWords actual.mem (outputArea c.cpu).base :=
    read_words_of_cells _ _ _ c.validOutput (by change 48 ≤ 48; decide) (fun p h => memory p (.inr (.inl h)))
  have abi := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu (serial_abi c native result)
  refine ⟨actual, scheduled, ⟨?_, ?_, ?_, ?_, ?_, abi, ?_⟩, native.borrowed_accesses c.permissions⟩
  · rw [← destination]
    exact result.result
  · exact (congrArg State.pc cpu).symm.trans result.pc
  · exact (congrArg State.sp cpu).symm.trans result.stack
  · exact (congrArg State.status cpu).symm.trans result.live
  · intro i
    exact (projection_read64 actual _).symm.trans ((congrArg (fun s => s.readReg64 (savedRegister i.val)) cpu).symm.trans
      ((projection_read64 out _).trans (result.saved i)))
  · intro p held stack output
    exact (memory p held).symm.trans (result.frame p stack output)

theorem scheduled_value {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ actual observed, LinkedSchedule (imageAt base) env 0 c.cpu observed actual ∧ ScheduledValue c actual ∧
      ∀ e ∈ observed, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨_, seen, native, result⟩ := serial c
  obtain ⟨out, walked, value, accesses⟩ := realize_value c env native result
  exact ⟨out, seen, walked, value, accesses⟩

end Crypto.BlsFpPow.ARM64
