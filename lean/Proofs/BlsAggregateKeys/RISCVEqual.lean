import Proofs.BlsAggregateKeys.RISCVSerial
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)

set_option maxRecDepth 21000
set_option maxHeartbeats 2900000

structure Call (base : Addr) where
  cpu : CPU
  machine : Machine
  entry : cpu.pc = base
  resources : Resources cpu.pc cpu
  addition : AdditionImage cpu
  board : ScalarBoard machine
  state : StateAgrees machine cpu

variable {base : Addr}

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule (sc c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc c.cpu) (event tick state)

def Call.session (c : Call base) (env : c.Environment) : Session :=
  ⟨c.cpu,c.resources,env.schedule,c.machine,c.board,c.state⟩

def Call.loop (c : Call base) (env : c.Environment) : LoopResources (c.session env) :=
  ⟨c.addition,env.event,env.permitted⟩

def Execution (c : Call base) (env : c.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ final, NativeRun env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

structure ScheduledResult (c : Call base) (out : CPU) : Prop extends Result c.cpu out where
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (sc c.cpu).protected p → ¬(sc c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem complete_pair {a b : Call base} (ea : a.Environment) (eb : b.Environment)
    (same : Public a.cpu b.cpu) :
    ∃ e x y, Execution a ea e x ∧ Execution b eb e y ∧ e.length ≤ instructionBound a.cpu ∧
      ScheduledResult a x ∧ ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc a.cpu) (memoryEvent op) := by
  obtain ⟨e,u,v,l,r,n,h,_⟩ := paired_serial (s := a.session ea) (b := b.session eb) same (a.loop ea) (b.loop eb)
  exact ⟨e,u.cpu,v.cpu,⟨u.machine,l.path.run,l.path.state,l.path.system⟩,
    ⟨v.machine,r.path.run,r.path.state,r.path.system⟩,n,⟨h,l.gp,l.tp,l.path.frame⟩,l.path.owned⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => sc c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := ScheduledResult
  stepBound := fun c => instructionBound c.cpu
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => Public a.cpu b.cpu

namespace bls_aggregate_keys

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨e,out,_,native,_,bound,result,rights⟩ :=
      complete_pair env env ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨out,e,native,bound,result,?_⟩
    intro observed hit access present
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp present
    exact rights observed hit a found
  · intro base a b ea eb same profile
    obtain ⟨e,x,y,left,right,_⟩ := complete_pair ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal

end bls_aggregate_keys
end Crypto.BlsAggregateKeys.RISCV64
