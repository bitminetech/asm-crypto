import Proofs.Ed25519Hash.RISCV64Scheduling
import Proofs.Ed25519PublicKey.RISCV64QualifiedSchedule
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (nativeInstruction NativeOp)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.HMACSHA256 (BorrowedNative)

structure Invocation (base : Addr) where
  call : NativeCall base
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine call.cpu

def Invocation.env {base : Addr} (c : Invocation base) := Environment c.call.scope

def Scheduled {base : Addr} (c : Invocation base) (env : c.env) (events : List (List Access)) (out : CPU) :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    c.machine c.call.cpu events next out ∧ ScheduledResult c.call c.machine next out

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => List Access → Nat
  scope c := c.call.scope
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result c out := ∃ next, ScheduledResult c.call c.machine next out
  stepBound c := 20000 * c.call.message.bytes.size + 1365600
  scheduled := Scheduled
  costed c env latency events out cost := Scheduled c env events out ∧ cost = (events.map latency).sum
  samePublic c d := PublicCall c.call.closeCall.toStreamingCall d.call.closeCall.toStreamingCall

namespace ed25519_hash

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun claim => claim.1)
  · intro base c env
    have publicSelf : PublicCall c.call.closeCall.toStreamingCall c.call.closeCall.toStreamingCall :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨events, next, _, out, _, ran, _, result, _, bounds, _, cost⟩ :=
      hash_scheduled_matched c.call c.call publicSelf env.schedule env.schedule
        0 0 c.machine c.machine c.board c.board c.state c.state
    refine ⟨out, events, ⟨next, ran, result⟩, cost, ⟨next, result⟩, ?_⟩
    intro e seen a haveAccess
    obtain ⟨native, found, rfl⟩ := List.mem_map.mp (show a ∈ e.map memoryEvent from haveAccess)
    exact bounds e seen native found
  · intro base a b envA envB same latency
    obtain ⟨events, m, n, outA, outB, runA, runB, resultA, resultB, _, _, _⟩ :=
      hash_scheduled_matched a.call b.call same envA.schedule envB.schedule
        0 0 a.machine b.machine a.board b.board a.state b.state
    exact ⟨outA, outB, events, (events.map latency).sum,
      ⟨⟨m, runA, resultA⟩, rfl⟩, ⟨⟨n, runB, resultB⟩, rfl⟩⟩

end ed25519_hash
end Crypto.Ed25519.Hash.RISCV64
