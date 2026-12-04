import Proofs.X25519Invert.ARM64PublicBoundary
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.AES128CTR.ARM64 (PublicRegisters preparedCallEvents)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)

private theorem product_length (site : CallSite) (s : Arm64.State) : (site.events s).length = 151 := by
  simp only [CallSite.events, preparedCallEvents, List.length_append, decodedEvents_length, List.length_singleton]
  cases site <;> decide +kernel

private theorem round_length (s : Arm64.State) (i : Fin 255) : (roundEvents s i).length ≤ 309 := by
  unfold roundEvents productEvents
  cases bit : exponent.testBit i.val <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, List.length_append, List.length_nil, decodedEvents_length, product_length] <;>
    decide +kernel

private theorem loop_length (s : Arm64.State) (n : Nat) (fits : n < 255) : (loopEvents n fits s).length ≤ 309 * (n + 1) := by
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
  have first : entry.length = 17 := by decide +kernel
  have last : finish.length = 12 := by decide +kernel
  omega

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => invertScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 80000
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule base env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

private theorem scheduled_inverts {base : BitVec 64} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule base env 0 c.cpu (boundaryEvents c.cpu) out ∧ Result c out ∧
      ∀ e ∈ boundaryEvents c.cpu, CallAccess (invertScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨serial, path, result, boundary⟩ := native_inverts c.cpu c.pc c.live c.caller c.callee c.exponentTable c.regions
  exact scheduled_from_native c env path result boundary

namespace x25519_invert

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, path, result, accesses⟩ := scheduled_inverts call env
    exact ⟨out, boundaryEvents call.cpu, path, boundary_bound call.cpu, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, scheduleA, _, _⟩ := scheduled_inverts a envA
    obtain ⟨outB, scheduleB, _, _⟩ := scheduled_inverts b envB
    have observations := boundary_events_public a b same
    rw [← observations] at scheduleB
    exact ⟨outA, outB, boundaryEvents a.cpu, (boundaryEvents a.cpu).length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end x25519_invert

end Crypto.X25519.Invert.ARM64
