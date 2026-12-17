import Proofs.KzgProofImpl.RISCVDomPost
import Proofs.KzgProofImpl.RISCVHandles
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.RISCV64 (Addr MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64 restricted_read restricted_write)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Evaluate.RISCV64 (restrictedCPU owned_cells)
open Crypto.Kzg.Evaluate.RISCV64.DomainSerial (Flags)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq)
variable {es fs gs : List (List Access)} {m n : Machine} {mem : Arm64.Memory} {a : Edge}

variable {j : Session c} {k' : Session d} {b : BorrowScope} {base : Addr}
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call)
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}

structure Opening (j : Session c) (s : CPU) (es : Events) : Prop where
  progress : Progress j es s
  fixed : Crypto.Kzg.ProofImpl.Fixed c.req (view c.entry) (view s)
  running : Running c s
  start : Initialized c.entry s
  pc : s.pc = c.base + 54#64

def ValidPoint (c : Context) := c.req.eval.Canonical (view c.entry)
def point (c : Context) := c.req.eval.atZ (view c.entry)

def evalCost (c : Context) := 21 + Evaluate.RISCV64.instructionBound ⟨c.entry⟩

theorem eval_bound (c : Context) (u : CPU) :
    21 + Evaluate.RISCV64.instructionBound (evalCtx u) = evalCost c := by
  simp only [evalCost,Evaluate.RISCV64.instructionBound,Evaluate.RISCV64.suffixCost,Evaluate.RISCV64.coreCost,
    Evaluate.RISCV64.missCost,Evaluate.RISCV64.loopsCost,Evaluate.RISCV64.batchCost,
    BatchInverse.RISCV64.instructionBound,Evaluate.batchCall]

theorem eval_pair (same : Public c d) (h : Opening j s es) (g : Opening k' t es)
    (a : ImageFacts j) (b : ImageFacts k') (l : ValidPoint c) (r : ValidPoint d) (eq : point c = point d) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      ValueAt c (view c.entry) u ∧ ValueAt d (view d.entry) v ∧ fs.length ≤ es.length + evalCost c := by
  obtain ⟨u,v,e,p,q,n⟩ := transit_pair (k := .evaluate) h.running g.running same
    (fun _ => h.start) (fun _ => g.start) trivial trivial h.pc g.pc
  obtain ⟨_,_,m,ha⟩ := h.progress.append p.path
  obtain ⟨_,_,o,hb⟩ := g.progress.append q.path
  have cl := h.fixed.canonical h.running.active.ready.layout.valid l
  have cr := g.fixed.canonical g.running.active.ready.layout.valid r
  let left := p.eval_call ha a cl
  let right := q.eval_call hb b cr
  have pt : (evalCtx {u with mem := m}).point = (evalCtx {v with mem := o}).point := (p.eval_point_actual ha).trans
    ((h.fixed.eval h.running.active.ready.layout.valid).1.trans (eq.trans
      (((g.fixed.eval g.running.active.ready.layout.valid).1.symm).trans (q.eval_point_actual hb).symm)))
  have pub := p.eval_public q same
  obtain ⟨_,_,steps,bound,lr,rr,le,re,lc,rc⟩ := eval_joined
    (evalEnv left (p.eval_map ha a) (es ++ e).length) (evalEnv right (q.eval_map hb b) (es ++ e).length)
    (by rw [same.base]) ⟨pub.base,pub.stack,pub.req⟩ pt
  obtain ⟨_,ph,fh,lh,ah⟩ := p.eval_progress ha a cl lr le lc
  obtain ⟨_,pg,fg,lg,ag⟩ := q.eval_progress hb b cr rr re rc
  refine ⟨_,_,_,ph,pg,(p.evaluated fh lh ah).value_at h.fixed,(q.evaluated fg lg ag).value_at g.fixed,?_⟩
  rw [List.length_append,List.length_append,Nat.add_assoc,← eval_bound c {u with mem := m}]
  exact Nat.add_le_add_left (Nat.add_le_add n bound) _

def domainCost := 21 + Domain.Qualified.RISCV64.stepBound + 1

theorem domain_pair (same : Public c d) (a : ImageFacts j) (b : ImageFacts k')
    (p : Progress j es s) (q : Progress k' es t)
    (h : ValueAt c (view c.entry) s) (g : ValueAt d (view d.entry) t)
    (l : ValidPoint c) (r : ValidPoint d) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      Seed c (view c.entry) u ∧ Seed d (view d.entry) v ∧ fs.length ≤ es.length + domainCost := by
  obtain ⟨u,v,e,x,y,n⟩ := transit_pair (k := .domain) h.running g.running same
    (by intro he;cases he) (by intro he;cases he) trivial trivial h.pc g.pc
  obtain ⟨_,_,m,ha⟩ := p.append x.path
  obtain ⟨_,_,o,hb⟩ := q.append y.path
  obtain ⟨f,_,_,bound,left,right⟩ := Evaluate.RISCV64.DomainSerial.paired_bound (x.domainCall ha a) (y.domainCall hb b)
    (x.domainEnv ha a) (y.domainEnv hb b) (by rw [domBase,domBase,same.base])
    (show u.reg 2#5 = v.reg 2#5 by rw [x.push.stack,y.push.stack,same.stack])
    (show u.reg 10#5 = v.reg 10#5 by rw [x.domain_request,y.domain_request,same.req])
    (show u.reg 1#5 = v.reg 1#5 by rw [x.push.ret,y.push.ret,same.base])
  obtain ⟨_,pa,la⟩ := x.domain_progress ha a left
  obtain ⟨_,pb,lb⟩ := y.domain_progress hb b right
  obtain ⟨_,_,_,ra,rb,k⟩ := rewind_pair la.reset lb.reset same
  refine ⟨_,_,_,pa.append ra.path,pb.append rb.path,
    h.start l la ra,g.start r lb rb,?_⟩
  simp only [List.length_append,domainCost,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add n (Nat.add_le_add bound k)) _

theorem through_loops (same : Public c d) (h : Opening j s es) (g : Opening k' t es)
    (a : ImageFacts j) (b : ImageFacts k') (l : ValidPoint c) (r : ValidPoint d) (eq : point c = point d)
    (left : c.req.Setup st (view c.entry)) (right : d.req.Setup st' (view d.entry)) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      CombinedArgs c st (view c.entry) u ∧ CombinedArgs d st' (view d.entry) v ∧
      fs.length ≤ ((es.length + evalCost c) + domainCost) + loopCost (nativeLoop j k') c := by
  obtain ⟨_,_,_,p,q,f,z,m⟩ := eval_pair same h g a b l r eq
  obtain ⟨_,_,_,u,v,x,y,n⟩ := domain_pair same a b p q f z l r
  obtain ⟨_,_,_,aa,bb,pa,pb,o⟩ := middle_pair (handle_hit same a b) same eq x y left right (u.left k') (v.right j)
  refine ⟨_,_,_,pa j rfl,pb k' rfl,aa,bb,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add (n.trans (Nat.add_le_add m (Nat.le_refl _))) o

#print axioms through_loops


end Crypto.Kzg.ProofImpl.RISCV64
