import Proofs.KzgBlobToPoly.ARMLoopTrace
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

structure Environment {base : Word} (c : Invocation base) where
  memory : c.Environment
  fpcr : BitVec 32

def framedSchedule {base : Word} (c : Invocation base) (env : Environment c)
    (events : List InstructionObservation) (out : State) : Prop :=
  FramedSchedule (imageAt base) env.memory modelStep (modelEnvironment env.memory) 0
    ⟨c.cpu, env.fpcr⟩ events ⟨out, env.fpcr⟩

theorem preserves_fpcr {base : Word} {c : Invocation base} (env : Environment c)
    {events : List InstructionObservation} {out : Crypto.ARM64.CallFrame.State}
    (run : FramedSchedule (imageAt base) env.memory modelStep (modelEnvironment env.memory)
      0 ⟨c.cpu, env.fpcr⟩ events out) : out.fpcr = env.fpcr := by
  have modelFrames : Crypto.Kzg.FrPow.ARM64.HardwareFPCRFrames modelStep := by
    intro _ _ _ _ actual
    unfold modelStep at actual
    cases actual
    rfl
  exact Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
    (advance := modelEnvironment env.memory) modelFrames (fun _ _ => rfl) run

def PinnedNativeResult {base : Word} (c : Invocation base) (out : State) : Prop :=
  Result c out ∧ PinnedResult (inputVector (n := c.n) c.cpu.mem (c.cpu.readReg64 .x0)) (fun i => (readLimbs out.mem (outputAt c i).base).value)

theorem result_refines_pinned {base : Word} {c : Invocation base} {out : State}
    (result : Result c out) : PinnedNativeResult c out :=
  ⟨result, pinned_result _ _ (fun i => (show Crypto.P256.ModAdd.Words from readLimbs out.mem (outputAt c i).base).value_lt)
    result.written⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu c.n
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := PinnedNativeResult
  stepBound := fun c => 276 * c.n + 21
  scheduled := framedSchedule
  costed := fun c env profile seen out cost =>
    framedSchedule c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_blob_to_poly

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, ran, budget, result, allowed⟩ := scheduled c env.memory
    exact ⟨out, events, lift_schedule ran env.fpcr, budget, result_refines_pinned result,
      fun item hit access member => (List.mem_singleton.mp member).symm ▸ allowed item hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, outB, events, runA, runB⟩ := paired same envA.memory envB.memory
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨lift_schedule runA envA.fpcr, rfl⟩, ⟨lift_schedule runB envB.fpcr, rfl⟩⟩

end kzg_blob_to_poly

end Crypto.Kzg.BlobToPoly.ARM64
