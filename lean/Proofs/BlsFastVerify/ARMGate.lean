import Proofs.BlsFastVerify.ARMAfter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

structure Decision (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) : Prop where
  same : memory (routed base s) = memory s
  result : if s.readReg64 .x0 = 0 then AtCompression l msg base a (routed base s)
    else Finished l msg base a (routed base s)

theorem Decision.encode (r : Decision l msg base a s) (h : SumDone l msg base a s)
    (p : Entry l msg dst base a) (ok : s.readReg64 .x0 = 0) :
    ToEncode l msg base a (routed base s) (dispatch .compress (routed base s)) := by
  have c := r.result
  rw [if_pos ok] at c
  exact h.toEncode p ok r.same (c.send p)

theorem SumDone.decisions (h : SumDone l msg base a s) (g : SumDone l msg base b t)
    (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (keys : l.keys.keys (memory a) = l.keys.keys (memory b)) (sp : a.sp = b.sp) :
    ∃ e : List (InstructionObservation), e.length ≤ 2 ∧ LinkedExecution (imageAt base) s e (routed base s) ∧
      LinkedExecution (imageAt base) t e (routed base t) ∧ s.readReg64 .x0 = t.readReg64 .x0 ∧
      Decision l msg base a s ∧ Decision l msg base b t := by
  have status : s.readReg64 .x0 = t.readReg64 .x0 :=
    h.result.status.trans ((congrArg BlsAggregateKeys.status keys).trans g.result.status.symm)
  have ia := p.image _ (h.toProgress.effect p)
  have ib := q.image _ (g.toProgress.effect q)

  have left := status_replay (decide (s.readReg64 .x0 = 0#64)) s h.pc
    (decide_eq_true_iff.symm) ia h.active.live
  have other := status_replay (decide (t.readReg64 .x0 = 0#64)) t g.pc
    (decide_eq_true_iff.symm) ib g.active.live
  have eq : s.sp = t.sp := by
    rw [h.active.stack,g.active.stack];unfold Stack.body stack;rw [sp]
  refine ⟨_,by change 1 ≤ 2; decide,left,?_,status,⟨rfl,h.route⟩,⟨rfl,g.route⟩⟩
  rw [eq,status]
  exact other

#print axioms Decision.encode
#print axioms SumDone.decisions

end Crypto.BlsFastVerify.ARM64.Stages
