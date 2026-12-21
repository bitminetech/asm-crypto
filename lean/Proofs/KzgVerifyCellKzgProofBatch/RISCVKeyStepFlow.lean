import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointVisit
import Proofs.KzgVerifyCellKzgProofBatch.RISCVTogether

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

theorem keyStep {rs : List Commitments.Round}
    (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (one : Commitments.Supply ctx.place l v u first)
    (two : Commitments.Supply ctx.place l v w second)
    (h : Commitments.Reach ctx.place l v u first rs p s)
    (g : Commitments.Reach ctx.place l v w second rs p t)
    (same : stack u = stack w) (lt : p.size < v.commitments.size)
    (left : Rights ctx s) (right : Rights ctx t)
    (env other : Ambient ctx.parent) (tick : Nat) (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ r signal out last, Commitments.Round.length r ≤ Commitments.allowance ctx.place v.commitments.size ∧
      Commitments.Step ctx.place l v u p s r signal out ∧
      Commitments.Step ctx.place l v w p t r signal last ∧
      Together ctx child env other tick m s x n t y (keyLog r) out last := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b,path⟩ :=
    keyVisit accept cover (one.entry h lt).1 (two.entry g lt).1 same left right env other tick lx ly
  have pa := one.returnSite h a
  have pb := two.returnSite g b
  rcases a.finish b same h.active.rights g.active.rights pa pb with
    ⟨key,log,ra,rb,len,ha,hb,keep,also,ga,gb⟩ | ⟨log,ra,rb,len,fail,err,ref⟩
  · exact ⟨_,some key,_,_,a.bound log len,
      .more a pa ra keep ⟨ha,ga⟩,.more b pb rb also ⟨hb,gb⟩,path.finish ra rb⟩
  · exact ⟨_,none,_,_,a.bound log (by omega),.bad a pa ra fail ref,.bad b pb rb err ref,path.finish ra rb⟩

#print axioms keyStep
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
