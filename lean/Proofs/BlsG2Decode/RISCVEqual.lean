import Proofs.BlsG2Decode.RISCVSerial
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsClearCofactor.RISCV64 (Retirement)

def SailExecution {base : Addr} (c : Call base) (env : Environment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, Retirement env.schedule 0 env.initial c.cpu events final out ∧
    Tracked env.schedule 0 env.initial c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.initial final

theorem Trace.execution {base : Addr} {c : Call base} {env : Environment c}
    {events : List (List Access)} {m : Machine} {out : CPU}
    (run : Trace c env events m out) : SailExecution c env events out :=
  ⟨m, run.run.retirement, run.run, run.state, run.system⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c out => Result base c.cpu out
  stepBound := fun _ => instructionBound
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g2_decode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    obtain ⟨events, _, _, out, _, count, path, _, result, _⟩ :=
      retire_pair c c env env ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨out, events, path.execution, count, result, ?_⟩
    intro e he a ha
    obtain ⟨native, member, rfl⟩ := List.mem_map.mp ha
    exact path.owned e he native member
  · intro base c d envC envD same profile
    obtain ⟨events, _, _, u, v, _, left, right, _⟩ := retire_pair c d envC envD same
    exact ⟨u, v, events, (events.map profile).sum, ⟨left.execution, rfl⟩, ⟨right.execution, rfl⟩⟩

end bls_g2_decode

#print axioms Trace.execution
#print axioms bls_g2_decode.equal

end Crypto.BlsG2Decode.RISCV64
