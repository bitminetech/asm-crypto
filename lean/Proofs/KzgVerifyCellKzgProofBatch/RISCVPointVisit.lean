import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointCouple

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (row)
open Crypto.RISCV64 (MemorySchedule)
variable {env : Ambient ctx.parent} {tick : Nat} {m n q : Machine} {x y z : CPU}
    {r : PointRow} {es : List Event}
open Validate (target launch after)
open Entrance.Rows (tested)
open Entrance (stack)
variable {other : Ambient ctx.parent} {o : Machine} {a b : CPU}
open Entrance.Blocks (Path)
open Commitments (keyRow)
open EthLib.Cryptography.Kzg (KZGCommitment)
variable {first second : CPU}

theorem keyVisit (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (h : Commitments.Invoke ctx.place l v u p s) (g : Commitments.Invoke ctx.place l v w p t)
    (same : stack u = stack w) (left : Rights ctx s) (right : Rights ctx t)
    (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ test args es a d i j f k one two,
      Commitments.Visit ctx.place l v u p s a i test args es f one ∧
      Commitments.Visit ctx.place l v w p t d j test args es k two ∧
      Together ctx child env other tick m s x n t y (nativeEvents test ++ nativeEvents args ++ es.map row)
        (after (keyRow l v p) ctx.place (tested .commitments s) one)
        (after (keyRow l v p) ctx.place (tested .commitments t) two) := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨log,pa,pb,len⟩ := h.here.cursor.paired g.here.cursor
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨_,_,va⟩ := (Flow.wrapper (child := child) left pa).visit env tick lx
  obtain ⟨_,_,vb⟩ := (Flow.wrapper (child := child) right pb).visit other tick ly
  obtain ⟨args,es,_,_,_,_,_,_,one,two,l0,r0,_,_,_,_,a,b⟩ :=
    pointCouple accept cover (h.here.enter h.lt h.args).1 h.start g.start eq h.site g.site
      (h.input.trans g.input.symm) va.rights vb.rights env other (tick + (nativeEvents log).length)
      va.live vb.live
  refine ⟨log,args,es,_,_,_,_,_,_,one,two,⟨h,len,pa,l0⟩,⟨g,len,pb,r0⟩,?_⟩
  rw [List.append_assoc]
  exact ⟨_,_,_,_,va.append a,vb.append b⟩

theorem proofVisit (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (h : Proofs.Invoke ctx.place l v u p ys ps s) (g : Proofs.Invoke ctx.place l v w p ys ps t)
    (same : stack u = stack w) (left : Rights ctx s) (right : Rights ctx t)
    (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ test args es a d i j f k one two,
      Proofs.Visit ctx.place l v u p ys ps s a i test args es f one ∧
      Proofs.Visit ctx.place l v w p ys ps t d j test args es k two ∧
      Together ctx child env other tick m s x n t y (nativeEvents test ++ nativeEvents args ++ es.map row)
        (after (ProofRows.row l v ps.length) ctx.place (tested .proofs s) one)
        (after (ProofRows.row l v ps.length) ctx.place (tested .proofs t) two) := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨log,pa,pb,len⟩ := h.here.cursor.paired g.here.cursor
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨_,_,va⟩ := (Flow.wrapper (child := child) left pa).visit env tick lx
  obtain ⟨_,_,vb⟩ := (Flow.wrapper (child := child) right pb).visit other tick ly
  obtain ⟨args,es,_,_,_,_,_,_,one,two,l0,r0,_,_,_,_,a,b⟩ :=
    pointCouple accept cover h.valid h.start g.start eq h.site g.site
      (h.input.trans g.input.symm) va.rights vb.rights env other (tick + (nativeEvents log).length)
      va.live vb.live
  refine ⟨log,args,es,_,_,_,_,_,_,one,two,⟨h,len,pa,l0⟩,⟨g,len,pb,r0⟩,?_⟩
  rw [List.append_assoc]
  exact ⟨_,_,_,_,va.append a,vb.append b⟩

#print axioms keyVisit
#print axioms proofVisit
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
