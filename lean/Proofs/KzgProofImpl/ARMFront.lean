import Proofs.KzgProofImpl.ARMHandles
import Proofs.KzgProofImpl.ARMMiddle
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.Kzg.Domain.Qualified.ARM64 (StaticMap Scheduled Call stepBound)
open Crypto.Kzg.QuotientInDomain.ARM64.DomainSerial (idle native frame)
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {es fs : List InstructionObservation} {st st' : TrustedSetup}

structure ImageFacts (c : Context) : Prop where
  eval : ∀ u : State, u.pc = Edge.receiver c.base .evaluate → u.sp = c.frame.low →
    Evaluate.ARM64.request u = c.req.eval →
    Unchanged c.req c.frame (view c.entry) (view u) →
    (∀ p, u.mem.perm p = c.entry.mem.perm p) → Evaluate.ARM64.Installed (evalCtx u)
  domain : ∀ u : State, u.pc = Edge.receiver c.base .domain → u.sp = c.frame.low →
    u.readReg64 .x0 = c.req.work →
    Unchanged c.req c.frame (view c.entry) (view u) →
    (∀ p, u.mem.perm p = c.entry.mem.perm p) → StaticMap (Edge.receiver c.base .domain) u
  resume : (Edge.link c.base .domain).toNat % 4 = 0
  hit : HitImage c c.entry

structure PrefixPath (c : Context) (t : State) (es : List InstructionObservation) : Prop where
  path : c.Path c.entry es t
  frame : Unchanged c.req c.frame (view c.entry) (view t)

theorem PrefixPath.append (h : PrefixPath c s es) (p : c.Path s fs t)
    (f : Unchanged c.req c.frame (view s) (view t)) : PrefixPath c t (es ++ fs) :=
  ⟨h.path.append p,h.frame.trans f⟩

structure Opening (c : Context) (s : State) (es : List InstructionObservation) : Prop where
  prefixPath : PrefixPath c s es
  fixed : Crypto.Kzg.ProofImpl.Fixed c.req (view c.entry) (view s)
  running : Running c s
  start : Initialized c.entry s
  pc : s.pc = c.base + 68#64

def ValidPoint (c : Context) := c.req.eval.Canonical (view c.entry)
def point (c : Context) := c.req.eval.atZ (view c.entry)

theorem eval_bound (a b : Evaluate.ARM64.Context) :
    Evaluate.ARM64.instructionBound a = Evaluate.ARM64.instructionBound b := by
  simp only [Evaluate.ARM64.instructionBound,Evaluate.ARM64.suffixCost,Evaluate.ARM64.coreCost,
    Evaluate.ARM64.missCost,Evaluate.ARM64.loopsCost,Evaluate.ARM64.batchCost,
    BatchInverse.ARM64.instructionBound,Evaluate.batchCall]

theorem Opening.resources (o : Opening c s es) (a : Transit c .evaluate s u fs)
    (im : ImageFacts c) (valid : ValidPoint c) : Evaluate.ARM64.Resources (evalCtx u) := by
  have prior := o.prefixPath.append a.path a.keep.frame
  exact a.eval_resources (o.fixed.canonical a.start.active.ready.layout.valid valid)
    (im.eval u a.push.pc a.push.stack a.evaluate_request prior.frame prior.path.keeps_permissions)

theorem Opening.returned {gs : List InstructionObservation} (o : Opening c s es)
    (a : Transit c .evaluate s u fs)
    (run : (evalCtx u).Path (evalCtx u).entry gs v) (res : Evaluate.ARM64.Result (evalCtx u).entry v) :
    ∃ t, PrefixPath c t ((es ++ fs) ++ gs) ∧ ValueAt c (view c.entry) t := by
  obtain ⟨t,p,r,frame⟩ := a.unmask_eval run res
  have l := a.push.active.ready.layout
  have stable := frame.keep l (fun _ x => l.eval_writable x)
  have after := a.evaluated frame r (a.push.active.step p stable)
  exact ⟨t,(o.prefixPath.append a.path a.keep.frame).append p stable.frame,after.value_at o.fixed⟩

def evalCost (c : Context) := 21 + Evaluate.ARM64.instructionBound ⟨c.entry⟩

theorem eval_pair (same : Public c d) (h : Opening c s es) (g : Opening d t es)
    (a : ImageFacts c) (b : ImageFacts d) (l : ValidPoint c) (r : ValidPoint d) (eq : point c = point d) :
    ∃ u v fs, PrefixPath c u fs ∧ PrefixPath d v fs ∧
      ValueAt c (view c.entry) u ∧ ValueAt d (view d.entry) v ∧ fs.length ≤ es.length + evalCost c := by
  obtain ⟨u,v,e,p,q,n⟩ := transit_pair (k := .evaluate) h.running g.running same
    (fun _ => h.start) (fun _ => g.start) trivial trivial h.pc g.pc
  have pt : (evalCtx u).point = (evalCtx v).point := p.eval_point.trans
    ((h.fixed.eval h.running.active.ready.layout.valid).1.trans (eq.trans
      (((g.fixed.eval g.running.active.ready.layout.valid).1.symm).trans q.eval_point.symm)))
  have lr : (evalCtx u).entry.readReg64 .lr = (evalCtx v).entry.readReg64 .lr := by
    change u.readReg64 .lr = v.readReg64 .lr
    rw [p.push.ret,q.push.ret,same.base]
  obtain ⟨_,_,j,x,y,m,ra,rb⟩ := Evaluate.ARM64.local_pair (p.eval_public q same)
    (h.resources p a l) (g.resources q b r) lr pt
  obtain ⟨_,a',la⟩ := h.returned p x ra
  obtain ⟨_,b',lb⟩ := g.returned q y rb
  refine ⟨_,_,_,a',b',la,lb,?_⟩
  rw [List.length_append,List.length_append,Nat.add_assoc]
  rw [eval_bound _ ⟨c.entry⟩] at m
  exact Nat.add_le_add_left (Nat.add_le_add n m) _

def Transit.domainCall (a : Transit c .domain s u fs) (prev : PrefixPath c s es)
    (im : ImageFacts c) : Call (Edge.receiver c.base .domain) :=
  let prior := prev.append a.path a.keep.frame
  ⟨u,a.domain_admit im.resume
    (im.domain u a.push.pc a.push.stack a.domain_request prior.frame prior.path.keeps_permissions)⟩

theorem Transit.domain_return {gs : List InstructionObservation}
    (a : Transit c .domain s u fs) (prev : PrefixPath c s es) (im : ImageFacts c)
    (run : Scheduled (a.domainCall prev im) (idle (a.domainCall prev im)) gs t) :
    PrefixPath c t ((es ++ fs) ++ gs) ∧ DomainDone c s t := by
  have p : c.Path u gs t := embed_domain (native run)
  have r := run.safe.2.1
  have keep := a.domain_frame (t := t) (fun q off => frame run q off)
  have l := a.push.active.ready.layout
  have stable := keep.keep l (fun p hp => .inl (l.valid.roots_inside p hp))
  exact ⟨(prev.append a.path a.keep.frame).append p stable.frame,
    a.domain_done (domain_returns r) (a.domain_value r) keep (a.push.active.step p stable)⟩

def domainCost := 21 + stepBound + 1

theorem domain_pair (same : Public c d) (a : ImageFacts c) (b : ImageFacts d)
    (p : PrefixPath c s es) (q : PrefixPath d t es)
    (h : ValueAt c (view c.entry) s) (g : ValueAt d (view d.entry) t)
    (l : ValidPoint c) (r : ValidPoint d) :
    ∃ u v fs, PrefixPath c u fs ∧ PrefixPath d v fs ∧
      Seed c (view c.entry) u ∧ Seed d (view d.entry) v ∧ fs.length ≤ es.length + domainCost := by
  obtain ⟨u,v,e,x,y,n⟩ := transit_pair (k := .domain) h.running g.running same
    (by intro he;cases he) (by intro he;cases he) trivial trivial h.pc g.pc
  obtain ⟨f,_,_,left,right,m⟩ := Evaluate.ARM64.DomainSerial.paired (x.domainCall p a) (y.domainCall q b)
    (by rw [same.base]) (show u.sp = v.sp by rw [x.push.stack,y.push.stack,same.stack])
    (show u.readReg64 .x0 = v.readReg64 .x0 by rw [x.domain_request,y.domain_request,same.req])
    (show u.readReg64 .lr = v.readReg64 .lr by rw [x.push.ret,y.push.ret,same.base])
  obtain ⟨pa,la⟩ := x.domain_return p a left
  obtain ⟨pb,lb⟩ := y.domain_return q b right
  obtain ⟨_,_,_,ra,rb,k⟩ := rewind_pair la.reset lb.reset same
  refine ⟨_,_,_,pa.append ra.path (.stack ra.stable),pb.append rb.path (.stack rb.stable),
    h.start l la ra,g.start r lb rb,?_⟩
  simp only [List.length_append,domainCost,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add n (Nat.add_le_add m k)) _

theorem through_loops (same : Public c d) (h : Opening c s es) (g : Opening d t es)
    (a : ImageFacts c) (b : ImageFacts d) (l : ValidPoint c) (r : ValidPoint d) (eq : point c = point d)
    (left : c.req.Setup st (view c.entry)) (right : d.req.Setup st' (view d.entry)) :
    ∃ u v fs, PrefixPath c u fs ∧ PrefixPath d v fs ∧
      CombinedArgs c st (view c.entry) u ∧ CombinedArgs d st' (view d.entry) v ∧
      fs.length ≤ ((es.length + evalCost c) + domainCost) + loopCost (nativeLoop c) c := by
  obtain ⟨_,_,_,p,q,f,j,m⟩ := eval_pair same h g a b l r eq
  obtain ⟨_,_,_,u,v,x,y,n⟩ := domain_pair same a b p q f j l r
  obtain ⟨_,_,_,aa,bb,pa,pb,sa,sb,o⟩ := middle_pair (handle_hit same) same eq x y left right
    (a.hit.keep u.path u.frame) (b.hit.keep v.path v.frame)
  refine ⟨_,_,_,⟨u.path.append pa,sa.stable⟩,⟨v.path.append pb,sb.stable⟩,aa,bb,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add (n.trans (Nat.add_le_add m (Nat.le_refl _))) o

#print axioms through_loops

end Crypto.Kzg.ProofImpl.ARM64
