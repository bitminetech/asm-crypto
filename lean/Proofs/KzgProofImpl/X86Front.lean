import Proofs.KzgProofImpl.X86DomPost
import Proofs.KzgProofImpl.X86Handles
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)
open Crypto.X86_64 (Environment ReportedAccess byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (shifted)
open Crypto.Kzg.Evaluate.X86_64 (same_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {es fs gs : List Event} {m n : Mem} {a : Edge}



open Crypto.Kzg.Domain.Qualified.X86_64 (Call StaticMap Invocation table frame incoming)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
variable {j : Session c} {k' : Session d}

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}

structure Opening (j : Session c) (s : Cpu) (es : List Event) : Prop where
  progress : Progress j es s
  fixed : Crypto.Kzg.ProofImpl.Fixed c.req (view c.entry) (view s)
  running : Running c s
  start : Initialized c.entry s
  pc : s.rip = c.base + 48#64

def ValidPoint (c : Context) := c.req.eval.Canonical (view c.entry)
def point (c : Context) := c.req.eval.atZ (view c.entry)

def evalCost (c : Context) := 21 + Evaluate.X86_64.instructionBound ⟨c.entry,c.adx,c.auth⟩

theorem eval_bound (c : Context) (u : Cpu) :
    21 + Evaluate.X86_64.instructionBound (evalCtx c u) = evalCost c := by
  simp only [evalCost,Evaluate.X86_64.instructionBound,Evaluate.X86_64.suffixCost,Evaluate.X86_64.coreCost,
    Evaluate.X86_64.missCost,Evaluate.X86_64.loopsCost,Evaluate.X86_64.batchCost,
    BatchInverse.X86_64.instructionBound,Evaluate.batchCall]
  rfl

theorem eval_pair (same : Public c d) (h : Opening j s es) (g : Opening k' t es)
    (a : ImageFacts j) (b : ImageFacts k') (l : ValidPoint c) (r : ValidPoint d) (eq : point c = point d) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      ValueAt c (view c.entry) u ∧ ValueAt d (view d.entry) v ∧ fs.length ≤ es.length + evalCost c := by
  obtain ⟨u,v,e,p,q,n⟩ := transit_pair (k := .evaluate) h.running g.running same
    (fun _ => h.start) (fun _ => g.start) (a.target _) (b.target _) h.pc g.pc
  obtain ⟨m,ha⟩ := h.progress.append p.path p.keep.frame
  obtain ⟨o,hb⟩ := g.progress.append q.path q.keep.frame
  obtain ⟨left,la,lp,lv⟩ := p.eval_enter (h.fixed.canonical h.running.active.ready.layout.valid l) a ha
  obtain ⟨right,ra,rp,rv⟩ := q.eval_enter (g.fixed.canonical g.running.active.ready.layout.valid r) b hb
  have pt : (evalCtx c {u with mem := m}).point = (evalCtx d {v with mem := o}).point := lp.trans (p.eval_point.trans
    ((h.fixed.eval h.running.active.ready.layout.valid).1.trans (eq.trans
      (((g.fixed.eval g.running.active.ready.layout.valid).1.symm).trans (q.eval_point.symm.trans rp.symm)))))
  have pub := p.eval_public q same
  obtain ⟨_,_,steps,bound,lr,rr,le,re,lc,rc⟩ := left.joined right
    (la.shift (es ++ e).length) (ra.shift (es ++ e).length) ⟨pub.base,pub.stack,pub.req,pub.adx⟩ pt
  obtain ⟨ph,fh,lh,ah⟩ := p.eval_progress ha la lv lr le lc
  obtain ⟨pg,fg,lg,ag⟩ := q.eval_progress hb ra rv rr re rc
  refine ⟨_,_,_,ph,pg,(p.evaluated fh lh ah).value_at h.fixed,(q.evaluated fg lg ag).value_at g.fixed,?_⟩
  rw [List.length_append,List.length_append,Nat.add_assoc,← eval_bound c {u with mem := m}]
  exact Nat.add_le_add_left (Nat.add_le_add n bound) _

def domainCost (c : Context) := 21 + Domain.Qualified.X86_64.stepBound c.profile + 1

theorem domain_pair (same : Public c d) (a : ImageFacts j) (b : ImageFacts k')
    (p : Progress j es s) (q : Progress k' es t)
    (h : ValueAt c (view c.entry) s) (g : ValueAt d (view d.entry) t)
    (l : ValidPoint c) (r : ValidPoint d) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      Seed c (view c.entry) u ∧ Seed d (view d.entry) v ∧ fs.length ≤ es.length + domainCost c := by
  obtain ⟨u,v,e,x,y,n⟩ := transit_pair (k := .domain) h.running g.running same
    (by intro he;cases he) (by intro he;cases he) (a.target _) (b.target _) h.pc g.pc
  obtain ⟨m,ha⟩ := p.append x.path x.keep.frame
  obtain ⟨o,hb⟩ := q.append y.path y.keep.frame
  have lr := (ha.held.link x.push.active.ready.layout x.push.stack).trans x.push.ret
  have rr := (hb.held.link y.push.active.ready.layout y.push.stack).trans y.push.ret
  obtain ⟨f,_,_,bound,left,right⟩ := Evaluate.X86_64.DomainSerial.paired_bound (x.domainCall ha a) (y.domainCall hb b)
    ((x.domainMap ha a).shift (es ++ e).length) ((y.domainMap hb b).shift (es ++ e).length)
    (by rw [Context.profile,Context.profile,same.adx]) (by rw [domBase,domBase,same.base,same.adx])
    (show u.regs.get .rsp = v.regs.get .rsp by rw [x.push.stack,y.push.stack,same.stack])
    (show u.regs.get .rdi = v.regs.get .rdi by rw [x.domain_request,y.domain_request,same.req])
    (lr.trans ((congrArg (fun z => Edge.link z .domain) same.base).trans rr.symm))
  obtain ⟨pa,la⟩ := x.domain_progress ha a left
  obtain ⟨pb,lb⟩ := y.domain_progress hb b right
  obtain ⟨_,_,_,ra,rb,k⟩ := rewind_pair la.reset lb.reset same
  refine ⟨_,_,_,pa.append ra.path (.stack ra.stable),pb.append rb.path (.stack rb.stable),
    h.start l la ra,g.start r lb rb,?_⟩
  simp only [List.length_append,domainCost,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add n (Nat.add_le_add bound k)) _

theorem through_loops (same : Public c d) (h : Opening j s es) (g : Opening k' t es)
    (a : ImageFacts j) (b : ImageFacts k') (l : ValidPoint c) (r : ValidPoint d) (eq : point c = point d)
    (left : c.req.Setup st (view c.entry)) (right : d.req.Setup st' (view d.entry)) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      CombinedArgs c st (view c.entry) u ∧ CombinedArgs d st' (view d.entry) v ∧
      fs.length ≤ ((es.length + evalCost c) + domainCost c) + loopCost (nativeLoop j k') c := by
  obtain ⟨_,_,_,p,q,f,z,m⟩ := eval_pair same h g a b l r eq
  obtain ⟨_,_,_,u,v,x,y,n⟩ := domain_pair same a b p q f z l r
  obtain ⟨_,_,_,aa,bb,pa,pb,o⟩ := middle_pair (handle_hit same a b) same eq x y left right (u.left k') (v.right j)
  refine ⟨_,_,_,pa j rfl,pb k' rfl,aa,bb,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add (n.trans (Nat.add_le_add m (Nat.le_refl _))) o

#print axioms through_loops

end Crypto.Kzg.ProofImpl.X86_64
