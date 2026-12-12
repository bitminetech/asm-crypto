import Proofs.Ed25519PointDecode.RISCV64Ambient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.HMACSHA256 (BorrowedNative)
open EthLib.Base.ByteOrder (ofLE)

structure Call (base : Addr) where
  cpu : CPU
  machine : Machine
  scope : BorrowScope
  geometry : CallerGeometry base scope cpu
  pc : cpu.pc = base
  board : ScalarBoard machine
  state : StateAgrees machine cpu

structure EnvironmentAt (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess scope (event tick s)

abbrev Call.Environment {base : Addr} (c : Call base) := EnvironmentAt c.scope

def Result {base : Addr} (c : Call base) (out : CPU) : Prop :=
  let input := fieldAt c.cpu (c.cpu.reg 10#5)
  AmbientResult c.scope c.cpu out (decodeCalls input) ∧
    (decodeCalls input).map (fun p => (ofLE p.1, ofLE p.2.1)) = reference input

def SailExecution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, DecoderSchedule env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope c := c.scope
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => 23 * fieldStageBound + 384
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic c d := SamePublic c.cpu d.cpu

namespace crypto_ed25519_point_decode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨events, final, out, native, state, stable, count, value, access, _⟩ :=
      c.geometry.decodeFromOriginal c.pc env.schedule 0 c.machine c.board c.state
    refine ⟨out, events, ⟨final, native, state, stable⟩, count, ⟨value, decodeCalls_value _⟩, ?_⟩
    intro e seen a used
    obtain ⟨event, member, rfl⟩ := List.mem_map.mp used
    exact access e seen event member
  · intro base c d envC envD same profile
    obtain ⟨events, finC, outC, finD, outD, runC, runD, modelC, modelD, stableC, stableD⟩ :=
      c.geometry.pairedPublic d.geometry c.pc d.pc same envC.schedule envD.schedule 0 0
        c.machine d.machine c.board d.board c.state d.state
    exact ⟨outC, outD, events, (events.map profile).sum,
      ⟨⟨finC, runC, modelC, stableC⟩, rfl⟩, ⟨⟨finD, runD, modelD, stableD⟩, rfl⟩⟩

end crypto_ed25519_point_decode
end Crypto.Ed25519.PointDecode.RISCV64
