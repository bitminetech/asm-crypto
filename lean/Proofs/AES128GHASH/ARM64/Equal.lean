import Proofs.AES128GHASH.ARM64.Serial
import Proofs.AES128GHASH.ARM64.TraceClean
import Proofs.HMACSHA256.BorrowedNative

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)

private theorem full_no_return (n : Nat) : (fullLoopCode n).all ordinary = true := by
  have block : fullCycleCode.all ordinary = true := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => simp [fullLoopCode, ih, block]

private theorem tail_no_return (n : Nat) : (optionalTail n).all ordinary = true := by
  have header : (emptyGate ++ fullGate).all ordinary = true := by decide +kernel
  have start : clearTail.all ordinary = true := by decide +kernel
  have byte : copyTailByte.all ordinary = true := by decide +kernel
  have select : selectTail.all ordinary = true := by decide +kernel
  have block : blockCode.all ordinary = true := by decide +kernel
  have copy (i : Nat) : (tailCopyCode i).all ordinary = true := by
    induction i with
    | zero => rfl
    | succ i ih => simp [tailCopyCode, ih, byte]
  unfold optionalTail
  split
  · rfl
  · simp only [tailCycleCode, prepareTailCode, List.all_append, header, start, select, block, copy,
      Bool.and_self]

theorem path_before_return (n : Nat) : (ghashPath n).dropLast.all ordinary = true := by
  have nonempty : finishCode ≠ [] := by decide +kernel
  have start : beginCode.all ordinary = true := by decide +kernel
  have finish : finishCode.dropLast.all ordinary = true := by decide +kernel
  simp only [ghashPath, List.dropLast_append_of_ne_nil nonempty, List.all_append, start, full_no_return,
    tail_no_return, finish, Bool.and_self]

theorem scheduled_ghash {base : BitVec 64} (call : Invocation base) (env : call.Environment) :
    ∃ out serial obs, Replay (image base) call.cpu (ghashPath (count call.cpu).toNat) obs serial ∧
      ScheduledExecution (image base) env 0 call.cpu obs out ∧ obs.length ≤ budget (count call.cpu).toNat ∧
      Result call out ∧ ∀ e ∈ obs, CallAccess (ghashScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨obs, serial, run, localCode, bound, result⟩ := call.serial
  obtain ⟨out, scheduled, agree, accesses⟩ := scheduled_of_serial call env run localCode result
  exact ⟨out, serial, obs, run, scheduled, bound, agree, accesses⟩

def ghashSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => ghashScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun call => budget (count call.cpu).toNat
  scheduled := fun {base} call env events out => ScheduledExecution (image base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (image base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun {base} a b => SameBlockPublic base a.cpu b.cpu

end AES128GHASH.ARM64

namespace Crypto.AES128CTR.ARM64.aes128_ghash

open AES128GHASH.ARM64
open Crypto.Baseline
open Crypto.ARM64.Imported

def requirements : Stateless.Requirements := ghashSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine ghashSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, _, events, _, native, bound, result, allowed⟩ := scheduled_ghash call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, _, obsA, serialA, actualA, _, _, _⟩ := scheduled_ghash a envA
    obtain ⟨outB, _, obsB, serialB, actualB, _, _, _⟩ := scheduled_ghash b envB
    have size : (count a.cpu).toNat = (count b.cpu).toNat := congrArg BitVec.toNat same.count
    rw [← size] at serialB
    rw [← ghash_replay_trace serialA serialB same (path_before_return _)] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end Crypto.AES128CTR.ARM64.aes128_ghash
