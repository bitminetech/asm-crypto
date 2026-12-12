import Proofs.BlsKeyValidate.RISCVSerial
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)

structure Call (base : Addr) where
  cpu : CPU
  machine : Machine
  entry : cpu.pc = base
  resources : Resources base cpu
  board : ScalarBoard machine
  state : StateAgrees machine cpu

structure EnvironmentAt (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess scope (event tick state)

abbrev Call.Environment {base : Addr} (c : Call base) := EnvironmentAt (scopeAt base c.cpu)

def SailExecution {base : Addr} {c : Call base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, NativeRun env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun {base} c out => Result base c.cpu out
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_key_validate

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun proof => proof.1)
  · intro base c env
    obtain ⟨events,final,_,out,_,count,path,_,result,_⟩ :=
      retire_pair (envS := env.schedule) (envT := env.schedule) c.entry c.entry c.resources c.resources
        ⟨rfl,rfl,rfl,rfl,rfl⟩ c.board c.board c.state c.state
    exact ⟨out,events,⟨final,path.run,path.state,path.system⟩,count,result,by
      intro e he a ha
      obtain ⟨native,member,rfl⟩ := List.mem_map.mp ha
      exact path.owned e he native member⟩
  · intro base a b envA envB same _
    obtain ⟨events,finA,finB,outA,outB,_,pathA,pathB,_,_⟩ :=
      retire_pair (envS := envA.schedule) (envT := envB.schedule)
        a.entry b.entry a.resources b.resources same a.board b.board a.state b.state
    exact ⟨outA,outB,events,events.length,
      ⟨⟨finA,pathA.run,pathA.state,pathA.system⟩,rfl⟩,⟨⟨finB,pathB.run,pathB.state,pathB.system⟩,rfl⟩⟩

#print axioms equal

end bls_key_validate
end Crypto.BlsKeyValidate.RISCV64
