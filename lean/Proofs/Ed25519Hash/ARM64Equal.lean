import Proofs.Ed25519Hash.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.SHA512Final.ARM64 (FramedSchedule MachineState)

structure Invocation (profile : LinkProfile) (base : BitVec 64) where
  call : ClosingCall profile base
  separated : HashSeparated call
  fpcr : BitVec 32

def Invocation.env {profile base} (c : Invocation profile base) :=
  BorrowEnvironment (hashScope c.call) (fun _ => True)

def specification (profile : LinkProfile) : BorrowedNative where
  State := Crypto.SHA512Final.ARM64.MachineState
  Event := InstructionObservation
  Call := Invocation profile
  Environment := Invocation.env
  Profile := fun _ => InstructionObservation → Nat
  scope c := hashScope c.call
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := ScheduledResult c.call out.cpu ∧ out.fpcr = c.fpcr ∧
    ∀ p, (hashScope c.call).shared p → out.cpu.mem.cells p = c.call.cpu.mem.cells p
  stepBound c := 18000 * c.call.message.bytes.size + 1221171
  scheduled c env events out := FramedSchedule env 0 ⟨c.call.cpu, c.fpcr⟩ events out
  costed c env latency events out cost :=
    FramedSchedule env 0 ⟨c.call.cpu, c.fpcr⟩ events out ∧ cost = (events.map latency).sum
  samePublic c d := HashPublic c.call d.call

namespace ed25519_hash

def requirements (profile : LinkProfile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) (fun claim => claim.1)
  · intro base c env
    have publicSelf : HashPublic c.call c.call := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨out, _, events, run, _, cost, result, _, bounds, _⟩ :=
      scheduledHash_matched c.call c.call publicSelf env env
    refine ⟨⟨out, c.fpcr⟩, events, run c.fpcr, cost, ⟨result, rfl, ?_⟩, ?_⟩
    · exact fun p held => result.shared p held (c.separated.disjoint p held)
    · intro e seen a haveAccess
      exact (List.mem_singleton.mp haveAccess).symm ▸ bounds e seen
  · intro base a b envA envB same latency
    obtain ⟨outA, outB, events, runA, runB, _, _, _, _, _⟩ :=
      scheduledHash_matched a.call b.call same envA envB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, events, (events.map latency).sum,
      ⟨runA a.fpcr, rfl⟩, ⟨runB b.fpcr, rfl⟩⟩

end ed25519_hash
end Crypto.Ed25519.Hash.ARM64
