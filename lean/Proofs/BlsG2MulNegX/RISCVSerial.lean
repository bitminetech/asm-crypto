import Proofs.BlsG2MulNegX.RISCVRunNeg

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Mul.Standard.RISCV64 (observations_count)
variable {d : Invocation base} {e f : Trace} {u v : CPU}

attribute [local irreducible] execute first second next finalState mul_resources neg_resources

def trace (entry u v : CPU) (e f : Trace) :=
  ((startEvents entry ++ e) ++ (nextEvents u ++ f)) ++ observations leave v

structure CallRoute (c : Invocation base) (s : CPU) (events : Trace) : Prop where
  phases : ∃ u v e f, ∃ a : Returned c u, firstRoute c e ∧ secondRoute a f ∧
    ExitReady c v ∧ events = trace c.cpu u v e f ∧ s = finalState v

structure CallResult (c : Invocation base) (s : CPU) : Prop where
  plus : Holds s.mem (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds s.mem (neg c.cpu) (negative (inputPoint c.cpu))
  caller : ReturnFacts c.cpu s
  status : s.reg 10#5 = 0#64

theorem native_call (c : Invocation base) : ∃ s e,
    Replay (linkedAt c.cpu) c.cpu e s ∧ CallRoute c s e ∧ CallResult c s := by
  obtain ⟨u,e,path,route,a⟩ := run_mul c
  obtain ⟨v,f,run,r,b⟩ := run_neg a
  have ret := release c b.sp b.s0 b.store b.status
  rw [show execute leave v = finalState v by unfold finalState;rfl] at ret
  refine ⟨finalState v,trace c.cpu u v e f,(path.append run).append b.replay,
    ⟨u,v,e,f,a,route,r,b,rfl,rfl⟩,?_,?_,ret.1,ret.2.1⟩
  · rw [ret.2.2];exact b.plus
  · rw [ret.2.2];exact b.minus

def stepsBound := ((19 + BlsG2Mul.Standard.RISCV64.stepsBound) + (3+359)) + 14

theorem call_count (a : CallRoute c s e) : e.length ≤ stepsBound := by
  obtain ⟨u,v,x,y,h,⟨_,mul⟩,⟨_,_,_,neg,rfl⟩,_,rfl,_⟩ := a.phases
  have limit := neg.bound
  unfold trace
  rw [List.length_append,List.length_append,List.length_append,BlsG2Mul.Standard.RISCV64.call_count mul]
  have a1 : (startEvents c.cpu).length = 19 := by
    simp only [startEvents,List.length_append,observations_count];rfl
  have a2 : (nextEvents u).length = 3 := by
    simp only [nextEvents,List.length_append,observations_count];rfl
  rw [a1,List.length_append,a2,observations_count]
  unfold stepsBound
  rw [show leave.length = 14 from rfl]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _) limit)) (Nat.le_refl _)

private theorem mul_public {b b' : Addr} (pc : b = b')
    {l : BlsG2Mul.Standard.RISCV64.Resources b} {r : BlsG2Mul.Standard.RISCV64.Resources b'}
    (x : BlsG2Mul.Standard.RISCV64.CallRoute (BlsG2Mul.Standard.RISCV64.clip l) s e)
    (y : BlsG2Mul.Standard.RISCV64.CallRoute (BlsG2Mul.Standard.RISCV64.clip r) t f)
    (a : BlsG2Mul.Standard.RISCV64.Same l.cpu r.cpu) : e = f := by
  subst b'
  exact BlsG2Mul.Standard.RISCV64.call_events x y
    ⟨a.pc,a.stack,a.src,a.key,a.dst,a.link⟩

private theorem neg_public {b b' : Addr} (pc : b = b')
    {l : BlsG2Neg.RISCV64.AmbientInvocation b} {r : BlsG2Neg.RISCV64.AmbientInvocation b'}
    {x y z u v w : Trace}
    (a : BlsG2Neg.RISCV64.Executed (BlsG2Neg.RISCV64.clipped l) x y z)
    (d : BlsG2Neg.RISCV64.Executed (BlsG2Neg.RISCV64.clipped r) u v w)
    (same : BlsG2Neg.RISCV64.source l.cpu = BlsG2Neg.RISCV64.source r.cpu ∧
      BlsG2Neg.RISCV64.destination l.cpu = BlsG2Neg.RISCV64.destination r.cpu ∧
      l.cpu.reg 2 = r.cpu.reg 2 ∧ l.cpu.reg 1 = r.cpu.reg 1) : x ++ y ++ z = u ++ v ++ w := by
  subst b'
  exact BlsG2Neg.RISCV64.same_trace a d same

theorem first_public (a : firstRoute c e) (b : firstRoute d f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  have p := first_ready c
  have q := first_ready d
  refine mul_public (congrArg mulBase same.pc) x y ?_
  rw [mul_cpu,mul_cpu]
  exact ⟨p.pc.trans ((congrArg mulBase same.pc).trans q.pc.symm),
    p.sp.trans (same.frameEq.trans q.sp.symm),p.src.trans (same.src.trans q.src.symm),
    p.key.trans ((by simp only [parameter,same.pc] : parameter c.cpu = parameter d.cpu).trans q.key.symm),
    p.dst.trans (same.dst.trans q.dst.symm),
    p.link.trans ((congrArg (· + 44#64) same.pc).trans q.link.symm)⟩

theorem second_public {p : Returned c s} {q : Returned d t}
    (a : secondRoute p e) (b : secondRoute q f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,_,_,x,rfl⟩ := a
  obtain ⟨_,_,_,y,rfl⟩ := b
  refine neg_public (congrArg negBase same.pc) x y ?_
  rw [neg_cpu,neg_cpu]
  exact ⟨p.ready.src.trans (same.dst.trans q.ready.src.symm),
    p.ready.dst.trans (same.out.trans q.ready.dst.symm),p.ready.sp.trans (same.frameEq.trans q.ready.sp.symm),
    p.ready.link.trans ((congrArg (· + 52#64) same.pc).trans q.ready.link.symm)⟩

theorem call_events (a : CallRoute c s e) (b : CallRoute d t f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨u,v,x,y,h,m,n,k,rfl,_⟩ := a.phases
  obtain ⟨u',v',x',y',h',m',n',k',rfl,_⟩ := b.phases
  have middleEq : u.pc = u'.pc := by rw [h.pc,h'.pc,same.pc]
  have last : v.pc = v'.pc := by rw [k.pc,k'.pc,same.pc]
  unfold trace
  rw [start_public same,first_public m m' same,next_public middleEq,second_public n n' same,
    leave_public last (k.sp.trans (same.frameEq.trans k'.sp.symm))]

#print axioms native_call
#print axioms call_count
#print axioms call_events
end Crypto.BlsG2MulNegX.RISCV64
