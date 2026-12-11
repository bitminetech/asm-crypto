import Proofs.X25519Invert.ARM64PublicBoundary
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BorrowedState
import Proofs.AES128CTR.ARM64Timing

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.AES128CTR.ARM64 (PublicRegisters preparedCallEvents TimingProfile instructionUnits)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)

private theorem product_length (site : CallSite) (s : Arm64.State) : (site.events s).length = 152 := by
  simp only [CallSite.events, preparedCallEvents, List.length_append, decodedEvents_length, List.length_singleton]
  cases site <;> decide +kernel

private theorem round_length (s : Arm64.State) (i : Fin 255) : (roundEvents s i).length ≤ 312 := by
  unfold roundEvents productEvents
  cases bit : exponent.testBit i.val <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, List.length_append, List.length_singleton, decodedEvents_length, product_length] <;>
    decide +kernel

private theorem loop_length (s : Arm64.State) (n : Nat) (fits : n < 255) : (loopEvents n fits s).length ≤ 312 * (n + 1) := by
  induction n generalizing s with
  | zero => exact round_length s ⟨0, fits⟩
  | succ n ih =>
    simp only [loopEvents, List.length_append]
    have first := round_length s ⟨n + 1, fits⟩
    have rest := ih (runRound s ⟨n + 1, fits⟩) (by omega)
    omega

private theorem boundary_bound (s : Arm64.State) : (boundaryEvents s).length ≤ 80000 := by
  simp only [boundaryEvents, List.length_append, decodedEvents_length]
  have rounds := loop_length (runDecoded entry s) 254 (by decide)
  have first : entry.length = 14 := by decide +kernel
  have last : finish.length = 12 := by decide +kernel
  omega

structure FullState where
  cpu : Arm64.State
  fpcr : BitVec 32

inductive FramedExecution (base : BitVec 64) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → FullState → List InstructionObservation → FullState → Prop where
  | nil (tick : Nat) (s : FullState) : FramedExecution base env tick s [] s
  | step {tick : Nat} {s out : FullState} {op : Arm64.Instr} {routine : Routine}
      {rest : List InstructionObservation}
      (form : StepForm op) (live : (env.advance tick s.cpu).status = .Running)
      (decoded : (routine.image base).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (routine.image base).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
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
  | step form live decoded fetched global safe _ ih => exact .step form live decoded fetched global safe ih

def specification : BorrowedNative where
  State := FullState
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Crypto.AES128CTR.ARM64.TimingProfile
  scope := fun {base} c => invertScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := fun c out => Result c out.cpu ∧ out.fpcr = c.fpcr
  stepBound := fun _ => 80000
  scheduled := fun {base} c env events out => FramedExecution base env 0 ⟨c.cpu, c.fpcr⟩ events out
  costed := fun {base} c env profile events out cost => FramedExecution base env 0 ⟨c.cpu, c.fpcr⟩ events out ∧ cost = profile.traceCost events
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

private theorem scheduled_inverts {base : BitVec 64} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule base env 0 c.cpu (boundaryEvents c.cpu) out ∧ Result c out ∧
      ∀ e ∈ boundaryEvents c.cpu, CallAccess (invertScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨serial, path, result, boundary⟩ := native_inverts c.cpu c.pc c.live c.caller c.callee c.exponentTable c.regions
  let view := c.clipped
  obtain ⟨_, clippedPath, _, _⟩ :=
    native_inverts view.cpu view.pc view.live view.caller view.callee view.exponentTable view.regions
  have same : PublicRegisters [0#5, 1#5, 30#5] view.cpu c.cpu := ⟨rfl, rfl, fun _ _ => rfl⟩
  have events := boundary_events_public view c same
  have owned := clippedPath.borrowed_accesses c.clippedRights
  rw [events] at owned
  exact scheduled_from_native c env path result boundary owned

namespace x25519_invert

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.cpu.readReg64 .x0, fun _ => 0⟩

theorem equal : BorrowedState.Equal requirements := by
  refine ⟨specification.equal ?_ ?_ (fun _ => instructionUnits) ?_, fun _ _ r => r.1.success⟩
  · intro base call env
    obtain ⟨out, path, result, accesses⟩ := scheduled_inverts call env
    exact ⟨⟨out, call.fpcr⟩, boundaryEvents call.cpu, FramedExecution.lift path _, boundary_bound call.cpu, ⟨result, rfl⟩,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ accesses e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, scheduleA, _, _⟩ := scheduled_inverts a envA
    obtain ⟨outB, scheduleB, _, _⟩ := scheduled_inverts b envB
    have observations := boundary_events_public a b same
    rw [← observations] at scheduleB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, boundaryEvents a.cpu, profile.traceCost (boundaryEvents a.cpu),
      ⟨FramedExecution.lift scheduleA _, rfl⟩, ⟨FramedExecution.lift scheduleB _, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end x25519_invert

end Crypto.X25519.Invert.ARM64
