import Proofs.KzgVerifyCellKzgProofBatch.RISCVVisit
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebaseStable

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

inductive Decoder (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | point {i m x es n y} (pc : x.pc = target ctx.place.base)
      (run : Crypto.KzgValidateG1.RISCV64.Execution env.schedule i m x es n y) :
      Decoder ctx env i m x (es.map row) n y
  | native {i m x es n y} (run : StagesRun env i m x (nativeEvents es) n y) :
      Decoder ctx env i m x (nativeEvents es) n y

def PointAccess (ctx : Context) : Prop :=
  ∀ {s}, Rights ctx s → s.pc = target ctx.place.base → PointSite (target ctx.place.base) s →
    Included (scopeAt (target ctx.place.base) s) ctx.parent

theorem returnedPoint {args : Events}
    (accept : Contains child (Decoder ctx)) (h : Validate.Start r ctx.place s)
    (site : PointSite (target ctx.place.base) (launch r ctx.place s))
    (g : Rights ctx (launch r ctx.place s)) (live : Live ctx.parent m (launch r ctx.place s) x)
    (inc : Included (scopeAt (target ctx.place.base) (launch r ctx.place s)) ctx.parent)
    (walk : Validate.Segment r ctx.place s (Rebase.callSchedule env tick live inc)
      (resumeRAM m (launch r ctx.place s).mem) args es n t) :
    Visit ctx child env tick m (launch r ctx.place s) x (es.map row) n (after r ctx.place s t) t := by
  obtain ⟨entry,_,mem⟩ := h.enter
  have diff : (launch r ctx.place s).pc ≠ t.pc := by
    rw [entry.pc,walk.pc]
    unfold target Validate.link
    split <;> bv_omega
  obtain ⟨path,now,sys,allow⟩ := Rebase.point env tick live inc walk.callRun diff
  have frame := Rebase.stable site walk.callRun
  have eq : after r ctx.place s t =
      keyAfter (scopeAt (target ctx.place.base) (launch r ctx.place s)) (launch r ctx.place s) t := by
    unfold after keyAfter
    rw [mem]
  rw [eq]
  exact ⟨.call (accept env (.point (live.agree.pc.symm.trans entry.pc) path)),now,sys,allow,
    g.advance frame,
    ⟨walk.callRun.value.gp,walk.callRun.value.tp⟩⟩

#print axioms returnedPoint
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
