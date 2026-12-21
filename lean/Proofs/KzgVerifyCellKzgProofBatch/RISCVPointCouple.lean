import Proofs.KzgVerifyCellKzgProofBatch.RISCVDecoder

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

open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

def Together (ctx : Context) (child : Extension ctx) (env other : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (n : Machine) (t y : CPU) (e : Log) (u w : CPU) :=
  ∃ f a j b, Visit ctx child env tick m s x e f u a ∧ Visit ctx child other tick n t y e j w b

theorem pointCouple (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (valid : r.Valid) (h : Validate.Start r ctx.place s) (g : Validate.Start r ctx.place t)
    (eq : s.reg 2 = t.reg 2)
    (one : PointSite (target ctx.place.base) (launch r ctx.place s))
    (two : PointSite (target ctx.place.base) (launch r ctx.place t))
    (data : callerBytes (launch r ctx.place s) = callerBytes (launch r ctx.place t))
    (left : Rights ctx s) (right : Rights ctx t) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ args es a d i j f k u w,
      Validate.Segment r ctx.place s a i args es f u ∧ Validate.Segment r ctx.place t d j args es k w ∧
      Together ctx child env other tick m s x n t y (nativeEvents args ++ es.map row)
        (after r ctx.place s u) (after r ctx.place t w) := by
  obtain ⟨args,pa,pb,len⟩ := h.body.paired g.body eq
  obtain ⟨i,a,va⟩ := (Flow.wrapper (child := child) left pa).visit env tick lx
  obtain ⟨j,b,vb⟩ := (Flow.wrapper (child := child) right pb).visit other tick ly
  obtain ⟨ea,sa,_⟩ := h.enter
  obtain ⟨eb,sb,_⟩ := g.enter
  have ia := cover va.rights ea.pc one
  have ib := cover vb.rights eb.pc two
  have pub := ea.same eb (sa.trans (eq.trans sb.symm)) data
  obtain ⟨es,f,k,u,w,bound,ra,rb⟩ := Crypto.KzgValidateG1.RISCV64.retire_pair
    (m := resumeRAM i (launch r ctx.place s).mem) (n := resumeRAM j (launch r ctx.place t).mem)
    (envS := Rebase.callSchedule env (tick + (nativeEvents args).length) va.live ia)
    (envT := Rebase.callSchedule other (tick + (nativeEvents args).length) vb.live ib)
    ea.pc eb.pc (ea.resources valid one) (eb.resources valid two) pub
    (va.live.board.of_system (fun _ _ => rfl)) (vb.live.board.of_system (fun _ _ => rfl))
    (Rebase.serialState va.live.agree va.live.state) (Rebase.serialState vb.live.agree vb.live.state)
  have runA : Validate.Segment r ctx.place s _ _ args es f u :=
    ⟨len,bound,pa,ra,ra.value.pc.trans ea.link,ra.value.stack.trans sa⟩
  have runB : Validate.Segment r ctx.place t _ _ args es k w :=
    ⟨len,bound,pb,rb,rb.value.pc.trans eb.link,rb.value.stack.trans sb⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,runA,runB,_,_,_,_,
    va.append (returnedPoint accept h one va.rights va.live ia runA),
    vb.append (returnedPoint accept g two vb.rights vb.live ib runB)⟩

#print axioms pointCouple
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
