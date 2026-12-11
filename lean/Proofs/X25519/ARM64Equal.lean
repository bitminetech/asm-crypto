import Proofs.X25519.ARM64PublicBoundary
import Proofs.X25519.ARM64StepBound
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.ARM64Timing

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.ARM64 (instructionUnits)

structure FullState where
  cpu : Arm64.State
  fpcr : BitVec 32

inductive FramedExecution (base : BitVec 64) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → FullState → List InstructionObservation → FullState → Prop where
  | nil (tick : Nat) (s : FullState) : FramedExecution base env tick s [] s
  | step {tick : Nat} {s out : FullState} {op : Arm64.Instr} {program : Arm64.Program}
      {rest : List InstructionObservation}
      (form : StepForm op) (linked : ImageAt base program)
      (live : (env.advance tick s.cpu).status = .Running)
      (decoded : program.fetch (env.advance tick s.cpu).pc = some op)
      (fetched : program.fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick s.cpu)) = GlobalTail (env.advance tick s.cpu))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : FramedExecution base env (tick + 1)
        ⟨Crypto.ChaCha20.ARM64.execute op (env.advance tick s.cpu), s.fpcr⟩ rest out) :
      FramedExecution base env tick s (instructionObservation op (env.advance tick s.cpu) :: rest) out

private theorem FramedExecution.lift {base : BitVec 64} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before events out}
    (run : LinkedSchedule base env tick before events out) (fpcr : BitVec 32) :
    FramedExecution base env tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step form linked live decoded fetched global safe _ ih =>
    exact .step form linked live decoded fetched global safe ih

def specification : BorrowedNative where
  State := FullState
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Crypto.AES128CTR.ARM64.TimingProfile
  scope := fun {base} c => callScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := fun call out => Result call out.cpu ∧ out.fpcr = call.fpcr
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => FramedExecution base env 0 ⟨c.cpu, c.fpcr⟩ events out
  costed := fun {base} c env profile events out cost =>
    FramedExecution base env 0 ⟨c.cpu, c.fpcr⟩ events out ∧ cost = profile.traceCost events
  samePublic := Invocation.publiclyAgrees

private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨serial, native⟩ := native_result call.toCaller
  obtain ⟨events, linked, bound⟩ := native.bounded.ran
  obtain ⟨out, schedule, result, accesses⟩ := scheduled_from_native call env native linked
  exact ⟨⟨out, call.fpcr⟩, events, FramedExecution.lift schedule _, bound, ⟨result, rfl⟩,
    fun e seen a selected => (List.mem_singleton.mp selected).symm ▸ accesses e seen⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same profile
  obtain ⟨_, left⟩ := native_result a.toCaller
  obtain ⟨_, right⟩ := native_result b.toCaller
  obtain ⟨events, traceA, traceB⟩ := NativeResult.paired a b left right same
  obtain ⟨outA, scheduleA, _, _⟩ := scheduled_from_native a envA left traceA
  obtain ⟨outB, scheduleB, _, _⟩ := scheduled_from_native b envB right traceB
  exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, events, profile.traceCost events,
    ⟨FramedExecution.lift scheduleA _, rfl⟩, ⟨FramedExecution.lift scheduleB _, rfl⟩⟩

namespace x25519

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => instructionUnits) (fun run => run.1)

#print axioms equal
end x25519

end Crypto.X25519.Ladder.ARM64
