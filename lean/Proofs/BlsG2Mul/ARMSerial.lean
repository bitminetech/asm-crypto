import Proofs.BlsG2Mul.ARMLeave

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 19000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Word} {c d : Invocation base} {s t : State} {e f : Trace}

def product (s : State) := run (inputScalar s) (inputPoint s) 256 G1.zero

def trace (s u v : State) (body tail : Trace) :=
  (((startEvents s ++ body) ++ decodedEvents InitSite.finish.code u) ++ tail) ++ leaveEvents v

structure CallRoute (c : Invocation base) (s : State) (ev : Trace) : Prop where
  phases : ∃ u v body tail, Start c ∧ LoopPath c (first c.cpu) u 256 G1.zero body ∧
    InitStep c .finish u ∧ AddStep c .finish (InitSite.finish.done u) v (product c.cpu) G1.zero tail ∧
    Left c v ∧ ev = trace c.cpu u v body tail ∧ s = finalState v

structure CallResult (c : Invocation base) (s : State) : Prop where
  value : Holds s.mem (output c.cpu) (reference (inputScalar c.cpu) (inputPoint c.cpu))
  caller : ReturnFacts c.cpu s
  status : s.readReg64 .x0 = 0#64
  platform : Platform c.cpu s
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] first InitSite.done finalState run

theorem native_call (c : Invocation base) :
    ∃ s e, LinkedExecution base c.cpu e s ∧ CallRoute c s e ∧ CallResult c s := by
  have a := start c
  obtain ⟨u,body,b⟩ := loop_path 256 (by decide) a.ready
  have z := b.exit.toActive.initialize .finish b.exit.pc
  have prev : Holds (InitSite.finish.done u).mem (work c.cpu) (product c.cpu) := by
    refine b.exit.acc.preserve (n := (InitSite.finish.done u).mem) c.acc_valid ?_
    exact fun p hit => z.frame p (fun h => c.acc_selected p ⟨hit,h⟩)
  obtain ⟨v,tail,add⟩ := z.active.add .finish (by decide) z.pc prev z.value
  have done := add.active.leave add.pc
  have path := (((a.path.append b.path).append z.run).append add.run).append done.path
  have keep := (((a.platform.trans b.platform).trans z.platform).trans add.platform).trans done.platform
  refine ⟨finalState v,trace c.cpu u v body tail,path,⟨u,v,body,tail,a,b,z,add,done,rfl,rfl⟩,
    ⟨?_,done.caller,done.status,keep,?_⟩⟩
  · rw [done.mem]
    exact add.value
  · intro p away
    rw [done.mem]
    exact add.active.outside p away

def stepsBound : Nat := (((44 + 256*roundSteps) + InitSite.finish.code.length) + addSteps .finish) + 9

theorem call_count (a : CallRoute c s e) : e.length = stepsBound := by
  obtain ⟨_,_,_,_,_,b,_,add,_,rfl,_⟩ := a.phases
  simp only [trace,List.length_append,start_length,b.rounds.length,decodedEvents_length,add.length,
    leave_length,stepsBound]

theorem call_events (a : CallRoute c s e) (b : CallRoute d t f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,_,_,_,ac,bc,zc,addc,_,rfl,_⟩ := a.phases
  obtain ⟨_,_,_,_,ad,bd,zd,addd,_,rfl,_⟩ := b.phases
  have entry := start_public c d same ac ad
  have body := bc.rounds.events bd.rounds same
  have init := InitSite.finish.events_public (bc.exit.pc.trans bd.exit.pc.symm)
    (bc.exit.stack_eq bd.exit.toActive same) zc.grants zd.grants
  have add := addc.events addd same (zc.pc.trans zd.pc.symm) (zc.active.stack_eq zd.active same)
  have done := leave_events addc.active addd.active (addc.pc.trans addd.pc.symm) same
  unfold trace
  rw [entry,body,init,add,done]

#print axioms native_call
#print axioms call_events
#print axioms call_count
end Crypto.BlsG2Mul.ARM64
