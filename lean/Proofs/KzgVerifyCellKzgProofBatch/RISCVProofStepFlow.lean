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

theorem proofStep {rs : List Proofs.Trace}
    (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (one : Proofs.Supply ctx.place l v u p ys first)
    (two : Proofs.Supply ctx.place l v w p ys second)
    (h : Proofs.Reach ctx.place l v u p ys first rs ps s)
    (g : Proofs.Reach ctx.place l v w p ys second rs ps t)
    (same : stack u = stack w) (lt : ps.length < v.commitments.size)
    (left : Rights ctx s) (right : Rights ctx t)
    (env other : Ambient ctx.parent) (tick : Nat) (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    ∃ r signal out last, RowTrace.length r ≤ Proofs.allowance ctx.place ∧
      Proofs.Step ctx.place l v u p ys ps s r signal out ∧
      Proofs.Step ctx.place l v w p ys ps t r signal last ∧
      Together ctx child env other tick m s x n t y (proofLog r) out last := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b,path⟩ :=
    proofVisit accept cover (one.entry h lt).1 (two.entry g lt).1 same left right env other tick lx ly
  have pa := one.returnSite h a
  have pb := two.returnSite g b
  rcases a.decidePair b pa pb with ⟨key,ha,hb,ga,gb⟩ | ⟨ha,hb,err⟩
  · obtain ⟨tail,ra,rb,len⟩ := ha.paired hb
    exact ⟨_,some key,_,_,a.cost tail (by omega),.more a ha ra ga,.more b hb rb gb,path.finish ra rb⟩
  · obtain ⟨tail,ra,rb,len⟩ := ha.paired hb
    exact ⟨_,none,_,_,a.cost tail (by omega),.bad a ha ra err,.bad b hb rb err,path.finish ra rb⟩

#print axioms proofStep
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
