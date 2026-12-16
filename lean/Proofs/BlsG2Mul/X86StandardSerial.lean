import Proofs.BlsG2Mul.X86StandardStart

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 21000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open EthLib.Cryptography.Bls (G1 G2)

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c d : Invocation base} {s t : Cpu} {e f : Trace}

def product (s : Cpu) := run (inputScalar s) (inputPoint s) 256 G1.zero

def trace (s u v : Cpu) (body tail : Trace) :=
  (((startEvents s ++ body) ++ InitSite.finish.events u) ++ tail) ++ parentTrace restoreCaller v

structure CallRoute (c : Invocation base) (s : Cpu) (ev : Trace) : Prop where
  phases : ∃ u v body tail, Start c ∧ LoopPath c (first c.cpu) u 256 G1.zero body ∧
    InitStep c .finish u ∧ AddStep c .finish (InitSite.finish.done u) v (product c.cpu) G1.zero tail ∧
    ev = trace c.cpu u v body tail ∧ s = execute restoreCaller v

structure CallResult (c : Invocation base) (s : Cpu) : Prop where
  value : Holds (byteView s.mem) (output c.cpu) (reference (inputScalar c.cpu) (inputPoint c.cpu))
  caller : Returned c.cpu s s
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.read p = c.cpu.mem.read p

attribute [local irreducible] first InitSite.done execute run

theorem native_call (c : Invocation base) :
    ∃ s e, Path c.cpu c.authority c.cpu e s ∧ CallRoute c s e ∧ CallResult c s := by
  have a := start c
  obtain ⟨u,body,b⟩ := loop_path 256 (by decide) a.ready
  have z := b.exit.toActive.initialize .finish b.exit.pc
  have prev : Holds (byteView (InitSite.finish.done u).mem) (work c.cpu) (product c.cpu) := by
    refine b.exit.acc.preserve (n := byteView (InitSite.finish.done u).mem) c.acc_valid ?_
    exact fun p hit => z.frame p (fun h => c.acc_selected p ⟨hit,h⟩)
  obtain ⟨v,tail,add⟩ := z.active.add .finish (by decide) z.pc prev z.value
  obtain ⟨done,ret⟩ := add.active.finish add.pc
  have path := (((a.path.append b.path).append z.run).append add.run).append done
  refine ⟨execute restoreCaller v,trace c.cpu u v body tail,path,⟨u,v,body,tail,a,b,z,add,rfl,rfl⟩,
    ?_,⟨ret.pc,ret.stack,ret.saved,ret.live,rfl,ret.status⟩,?_⟩
  · rw [ret.memory]
    exact add.value
  · intro p hp
    rw [ret.memory]
    exact byte_from_cells (add.active.outside p hp)

def startSteps := capture.length + InitSite.start.steps + seedCounter.length
def stepsBound := (((startSteps + 256 * roundSteps) + InitSite.finish.steps) + addSteps .finish) + restoreCaller.length

theorem call_count (a : CallRoute c s e) : e.length = stepsBound := by
  obtain ⟨_,_,_,_,_,b,_,add,rfl,_⟩ := a.phases
  simp only [trace,List.length_append,startEvents,b.rounds.length,parent_length,InitSite.length,add.length,
    startSteps,stepsBound]

theorem call_events (a : CallRoute c s e) (b : CallRoute d t f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨x,v,_,_,ac,bc,zc,addc,rfl,_⟩ := a.phases
  obtain ⟨y,w,_,_,ad,bd,zd,addd,rfl,_⟩ := b.phases
  have entry := start_public ac ad same
  have body := bc.rounds.events bd.rounds same
  have init := InitSite.finish.events_public (s := x) (t := y)
    ⟨bc.exit.live,bd.exit.live,bc.exit.pc.trans bd.exit.pc.symm,bc.exit.stack_eq bd.exit.toActive same⟩
  have add := addc.events addd same (zc.pc.trans zd.pc.symm) zc.active zd.active
  have done := restore_public v w addc.active.live addd.active.live (addc.pc.trans addd.pc.symm)
    (addc.active.stack_eq addd.active same)
  unfold trace
  rw [entry,body,init,add,done]

#print axioms native_call
#print axioms call_events
#print axioms call_count
end Crypto.BlsG2Mul.Standard.X86_64
