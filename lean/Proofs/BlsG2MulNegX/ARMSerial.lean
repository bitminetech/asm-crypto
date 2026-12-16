import Proofs.BlsG2MulNegX.ARMRun

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4600000
namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Neg.ARM64 (inputAddress outputAddress)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.BlsG2Neg (pointAt)

variable {base : Word} {c d : Invocation base} {s t u v w : State} {e f : Trace}

def trace (s v t : State) (e f : Trace) := (firstPhase s v e ++ f) ++ decodedEvents finish t

structure CallRoute (c : Invocation base) (s : State) (events : Trace) : Prop where
  phases : ∃ v w t e f, ∃ a : Mid c v w e, negRoute (base := base) a.ready.resources f ∧
    ExitReady c t ∧ events = trace c.cpu v t e f ∧ s = finalState t

structure CallResult (c : Invocation base) (s : State) : Prop where
  plus : Holds s.mem (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds s.mem (neg c.cpu) (negative (inputPoint c.cpu))
  caller : ReturnFacts c.cpu s
  status : s.readReg64 .x0 = 0#64
  platform : Platform c.cpu s

theorem complete_neg (a : Mid c v w e) (run : LinkedExecution base w f t)
    (route : negRoute (base := base) a.ready.resources f) (r : Resumed w t)
    (out : BlsG2Neg.EthLibResult (pointAt w.mem (inputAddress w)) (pointAt t.mem (outputAddress w)))
    (keep : Protected c t) (plus : Holds t.mem (pos c.cpu) (positive (inputPoint c.cpu))) :
    LinkedExecution base c.cpu (trace c.cpu v t e f) (finalState t) ∧
    CallRoute c (finalState t) (trace c.cpu v t e f) ∧ CallResult c (finalState t) := by
  have path := a.path.append run
  have exit : ExitReady c t :=
    ⟨stable path keep.outside,r.caller.returns.trans a.ready.link,r.caller.stack.trans a.ready.stack,
      r.caller.live,keep.frameEq⟩
  have done := exit.restore
  rw [a.ready.src,a.ready.dst] at out
  have minus := neg_output a.ready.point out
  refine ⟨path.append done.path,⟨v,w,t,e,f,a,route,exit,rfl,rfl⟩,?_,?_,done.caller,
    done.status.trans r.status,(a.platform.trans (platform_of_reg r.platform)).trans (finish_frame t)⟩
  · rw [done.memory]; exact plus
  · rw [done.memory]; exact minus

theorem native_call (c : Invocation base) : ∃ s e,
    LinkedExecution base c.cpu e s ∧ CallRoute c s e ∧ CallResult c s := by
  obtain ⟨v,w,e,a⟩ := run_mul c
  obtain ⟨t,f,run,route,r,out,same⟩ := neg_path (base := base) a.ready.resources
  obtain ⟨keep,plus⟩ := neg_protected (v := t) a.ready a.protect same
  exact ⟨_,_,complete_neg (t := t) (f := f) a run route r out keep plus⟩

def stepsBound : Nat := 12 + BlsG2Mul.ARM64.stepsBound + 3 + 107 + 7

theorem call_count (a : CallRoute c s e) : e.length ≤ stepsBound := by
  obtain ⟨v,w,t,m,n,b,j,_,rfl,_⟩ := a.phases
  obtain ⟨u,h,route⟩ := b.route
  unfold trace firstPhase
  rw [List.length_append,List.length_append,List.length_append,List.length_append,head_length,
    middle_length,finish_length,mul_count (base := base) route]
  exact Nat.add_le_add_right (Nat.add_le_add_left (neg_count (base := base) j) _) _

theorem call_events (a : CallRoute c s e) (b : CallRoute d t f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨v,w,z,m,n,x,j,g,rfl,_⟩ := a.phases
  obtain ⟨v',w',z',m',n',y,k,h,rfl,_⟩ := b.phases
  obtain ⟨u,p,pm⟩ := x.route
  obtain ⟨u',q,qm⟩ := y.route
  have mul : m = m' := mul_public (base := base) pm qm
    ⟨p.stack.trans ((congrArg (· - 96#64) same.stack).trans q.stack.symm),
      p.src.trans (same.src.trans q.src.symm),p.key.trans q.key.symm,
      p.dst.trans (same.posEq.trans q.dst.symm),p.link.trans q.link.symm⟩
  have negEq : n = n' := neg_public (base := base) j k
    ⟨x.ready.stack.trans ((congrArg (· - 96#64) same.stack).trans y.ready.stack.symm),
      x.ready.src.trans (same.posEq.trans y.ready.src.symm),x.ready.dst.trans (same.negEq.trans y.ready.dst.symm),
      x.ready.link.trans y.ready.link.symm⟩
  have mid := middle_public (x.returned.trans y.returned.symm)
    (x.stack.trans ((congrArg (· - 96#64) same.stack).trans y.stack.symm))
  unfold trace firstPhase
  rw [head_public same,mul,mid,negEq,finish_public g h same]

#print axioms native_call
#print axioms call_count
#print axioms call_events
end Crypto.BlsG2MulNegX.ARM64
