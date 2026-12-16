import Proofs.BlsG2MulNegX.X86Run

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace parent_length)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

structure Same (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  src : point s = point t
  posEq : pos s = pos t
  negEq : neg s = neg t
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c d : Invocation base} {s t : Cpu} {e f : Trace}

def trace (s a v t : Cpu) (m n : Trace) :=
  ((((parentTrace capture s ++ mulEvents a) ++ m) ++ negEvents v) ++ n) ++ parentTrace restoreCaller t

structure CallRoute (c : Invocation base) (out : Cpu) (events : Trace) : Prop where
  phases : ∃ a u v w t m n, Began c a ∧ ∃ h : MulReady c u, mulRoute (base := base) h.resources v m ∧
    Product c v ∧ ∃ k : NegReady c w, negRoute (base := base) k.resources n ∧ Signed c t ∧
      events = trace c.cpu a v t m n ∧ out = execute restoreCaller t

structure CallResult (c : Invocation base) (out : Cpu) : Prop where
  plus : Holds (byteView out.mem) (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds (byteView out.mem) (neg c.cpu) (negative (inputPoint c.cpu))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

attribute [local irreducible] captured first second execute

theorem native_call (c : Invocation base) : ∃ out e, Path c.cpu c.authority c.cpu e out ∧
    CallRoute c out e ∧ CallResult c out := by
  have a := begin_call c
  obtain ⟨head,h⟩ := a.enter
  obtain ⟨v,m,body,mul,mres⟩ := mul_path (c := c) h.resources rfl
  have p := h.returned mres
  obtain ⟨mid,k⟩ := p.enter
  obtain ⟨t,n,tail,negated,nres,same⟩ := neg_path (c := c) k.resources rfl
  have done := k.returned nres same
  obtain ⟨last,r⟩ := done.finish
  have path := ((((a.path.append head).append body).append mid).append tail).append last
  refine ⟨_,_,path,⟨_,_,v,_,t,m,n,a,h,mul,p,k,negated,done,rfl,rfl⟩,?_,?_,
    r.pc,r.stack,r.saved,r.status.trans done.status,r.live,?_⟩
  · rw [r.memory];exact done.plus
  · rw [r.memory];exact done.minus
  · intro q away;rw [r.memory];exact byte_from_cells (done.outside q away)

def stepsBound := 7 + 5 + BlsG2Mul.Standard.X86_64.stepsBound + 3 + 217 + 8

theorem call_count (a : CallRoute c s e) : e.length ≤ stepsBound := by
  obtain ⟨b,u,v,w,y,m,n,_,h,r,_,k,j,_,rfl,_⟩ := a.phases
  obtain ⟨x,z,l,negated,rfl⟩ := j
  unfold trace
  rw [List.length_append,List.length_append,List.length_append,List.length_append,List.length_append,
    parent_length,parent_length,BlsG2Mul.Standard.X86_64.call_count r]
  have fe : (mulEvents b).length = 5 := by rw [mulEvents,List.length_append,parent_length];rfl
  have se : (negEvents v).length = 3 := by rw [negEvents,List.length_append,parent_length];rfl
  rw [fe,se]
  exact Nat.add_le_add_right (Nat.add_le_add_left (BlsG2Neg.X86_64.path_bound negated) _) _

theorem call_events (a : CallRoute c s e) (b : CallRoute d t f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨s₁,u,v,w,y,m,n,i,h,r,p,k,j,g,rfl,_⟩ := a.phases
  obtain ⟨s₂,u',v',w',y',m',n',i',h',r',p',k',j',g',rfl,_⟩ := b.phases
  have sp : activeStack c.cpu = activeStack d.cpu := by rw [activeStack,activeStack,same.stack]
  have start := capture_public _ _ c.live d.live (c.pc.trans d.pc.symm) same.stack
  have mul : m = m' := BlsG2Mul.Standard.X86_64.call_events r r'
    ⟨h.sp.trans ((congrArg (· - 8#64) sp).trans h'.sp.symm),h.src.trans (same.src.trans h'.src.symm),
     h.key.trans h'.key.symm,h.dst.trans (same.posEq.trans h'.dst.symm),h.ret.trans h'.ret.symm⟩
  have negEq : n = n' := by
    obtain ⟨_,_,_,x,rfl⟩ := j
    obtain ⟨_,_,_,z,rfl⟩ := j'
    exact BlsG2Neg.X86_64.trace_public x z
      ⟨k.src.trans (same.posEq.trans k'.src.symm),k.dst.trans (same.negEq.trans k'.dst.symm),
       k.sp.trans ((congrArg (· - 8#64) sp).trans k'.sp.symm),k.ret.trans k'.ret.symm⟩
  have front : mulEvents s₁ = mulEvents s₂ := by
    rw [mulEvents,mulEvents,arg_events _ i.live,arg_events _ i'.live,i.pc,i'.pc,i.sp,i'.sp,sp]
  have mid : negEvents v = negEvents v' := by
    rw [negEvents,negEvents,sign_events _ p.live,sign_events _ p'.live,p.pc,p'.pc,p.sp,p'.sp,sp]
  have last := restore_public y y' g.live g'.live (g.pc.trans g'.pc.symm) (g.sp.trans (sp.trans g'.sp.symm))
  unfold trace
  rw [start,front,mul,mid,negEq,last]

#print axioms native_call
#print axioms call_events
#print axioms call_count
end Crypto.BlsG2MulNegX.X86_64
