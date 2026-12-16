import Proofs.BlsG2Mul.RISCVStandardStart

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 19000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Addr} {c d : Invocation base} {s t : CPU} {e f : Trace}

def product (s : CPU) := run (inputScalar s) (inputPoint s) 256 G1.zero

def trace (s v : CPU) (body tail : Trace) :=
  ((startEvents s ++ body) ++ tail) ++ observations leave v

structure CallRoute (c : Invocation base) (s : CPU) (ev : Trace) : Prop where
  phases : ∃ u v body tail, LoopPath c (first c.cpu) u 256 G1.zero body ∧
    AddStep c .finish u v (product c.cpu) G1.zero tail ∧
    ev = trace c.cpu v body tail ∧ s = execute leave v

structure CallResult (c : Invocation base) (s : CPU) : Prop where
  value : Holds s.mem (output c.cpu) (reference (inputScalar c.cpu) (inputPoint c.cpu))
  caller : ReturnFacts c.cpu s
  status : s.reg 10#5 = 0#64
  outside : ∀ p, ¬(scopeAt c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] first execute run

theorem native_call (c : Invocation base) :
    ∃ s e, Replay (linkedAt c.cpu) c.cpu e s ∧ CallRoute c s e ∧ CallResult c s := by
  have a := start c
  obtain ⟨u,body,b⟩ := loop_path 256 (by decide) a.ready
  have zero : Holds u.mem (Child.finish.second c.cpu) G1.zero :=
    infinity_point_of_model _ _ b.exit.toCurrent.literal
  obtain ⟨v,tail,add⟩ := b.exit.toActive.add .finish (by decide) b.exit.pc b.exit.acc zero
  obtain ⟨done,ret,status,mem⟩ := add.active.finish add.pc
  have path := ((a.path.append b.path).append add.run).append done
  refine ⟨execute leave v,trace c.cpu v body tail,path,⟨u,v,body,tail,b,add,rfl,rfl⟩,?_,ret,status,?_⟩
  · rw [mem]
    exact add.value
  · rw [mem]
    exact add.active.outside

def startSteps := ((span 0 14).length + enterPointers.length) +
  (initArgs.length + 36 * roundCopy.length + initCounter.length)
def stepsBound := ((startSteps + 256 * roundSteps) + addSteps .finish) + leave.length

theorem call_count (a : CallRoute c s e) : e.length = stepsBound := by
  obtain ⟨_,_,_,_,b,add,rfl,_⟩ := a.phases
  simp only [trace,startEvents,initEvents,List.length_append,b.rounds.length,observations_count,add.length,
    copy_count,startSteps,stepsBound]

theorem call_events (a : CallRoute c s e) (b : CallRoute d t f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,_,_,_,bc,addc,rfl,_⟩ := a.phases
  obtain ⟨_,_,_,_,bd,addd,rfl,_⟩ := b.phases
  have entry := start_public (c := c) (d := d) same
  have body := bc.rounds.events bd.rounds same
  have add := addc.events addd same (by rw [bc.exit.pc,bd.exit.pc,same.pc])
  have done := leave_public (by rw [addc.pc,addd.pc,same.pc]) (addc.active.stack_eq addd.active same)
  unfold trace
  rw [entry,body,add,done]

#print axioms native_call
#print axioms call_events
#print axioms call_count
end Crypto.BlsG2Mul.Standard.RISCV64
