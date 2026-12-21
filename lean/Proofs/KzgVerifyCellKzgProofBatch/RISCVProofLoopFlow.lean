import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofStepFlow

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


open Proofs (Run Here Reach Supply allowance Trace)
variable {rs : List Trace}

theorem proofProgress
    (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (one : Supply ctx.place l v u p ys first) (two : Supply ctx.place l v w p ys second)
    (same : stack u = stack w) (fuel : Nat)
    (h : Reach ctx.place l v u p ys first rs ps s)
    (g : Reach ctx.place l v w p ys second rs ps t)
    (enough : v.commitments.size ≤ ps.length + fuel)
    (prior : Together ctx child env other tick m first x n second y (rs.flatMap proofLog) s t) :
    ∃ log code a b, ValidationLog.length log ≤ (rs.map RowTrace.length).sum + fuel * allowance ctx.place + 3 ∧
      Run ctx.place l v u p ys first log code a ∧ Run ctx.place l v w p ys second log code b ∧
      Together ctx child env other tick m first x n second y (rows (fun xs => xs.map row) log) a b := by
  induction fuel generalizing rs ps s t with
  | zero =>
    have ge : ¬ps.length < v.commitments.size := by omega
    have left : Here ctx.place l v u p ys ps s := h.here
    have right : Here ctx.place l v w p ys ps t := g.here
    obtain ⟨log,l0,r0,count⟩ := left.cursor.paired right.cursor
    have done := (left.done ge).1
    refine ⟨⟨rs,log⟩,some ps,_,_,?_,.complete h done ⟨l0,rfl⟩,.complete g done ⟨r0,rfl⟩,prior.finish l0 r0⟩
    simp [ValidationLog.length,count]
  | succ fuel ih =>
    by_cases lt : ps.length < v.commitments.size
    · obtain ⟨_,_,_,_,va,vb⟩ := prior
      obtain ⟨r,signal,out,last,bound,pa,pb,both⟩ := proofStep accept cover one two h g same lt
        va.rights vb.rights env other _ va.live vb.live
      have more : Together ctx child env other tick m first x n second y
          ((rs ++ [r]).flatMap proofLog) out last := by
        simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
          using Together.append va vb both
      rw [Nat.succ_mul]
      cases signal with
      | none =>
        refine ⟨⟨rs ++ [r],[]⟩,none,out,last,?_,.error h pa,.error g pb,?_⟩
        · simp only [ValidationLog.length,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil]
          omega
        · change Together _ _ _ _ _ _ _ _ _ _ _ (((rs ++ [r]).flatMap proofLog) ++ []) out last
          rw [List.append_nil]
          exact more
      | some key =>
        have size : (ps ++ [key]).length = ps.length + 1 := by simp
        obtain ⟨log,code,a,b,len,l0,r0,tail⟩ :=
          ih (h.append pa pa.next.1) (g.append pb pb.next.1) (by omega) more
        simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at len
        exact ⟨log,code,a,b,by omega,l0,r0,tail⟩
    · obtain ⟨log,code,a,b,len,l0,r0,tail⟩ := ih h g (by omega) prior
      rw [Nat.succ_mul]
      exact ⟨log,code,a,b,by omega,l0,r0,tail⟩

theorem proofLoop (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (one : Supply ctx.place l v u p ys first) (two : Supply ctx.place l v w p ys second)
    (same : stack u = stack w)
    (h : Here ctx.place l v u p ys [] first) (g : Here ctx.place l v w p ys [] second)
    (left : Rights ctx first) (right : Rights ctx second)
    (env other : Ambient ctx.parent) (tick : Nat) (lx : Live ctx.parent m first x) (ly : Live ctx.parent n second y) :
    ∃ log code a b, ValidationLog.length log ≤ v.commitments.size * allowance ctx.place + 3 ∧
      Run ctx.place l v u p ys first log code a ∧ Run ctx.place l v w p ys second log code b ∧
      Together ctx child env other tick m first x n second y (rows (fun xs => xs.map row) log) a b := by
  obtain ⟨log,code,a,b,len,l0,r0,run⟩ := proofProgress accept cover one two same v.commitments.size
    (.start h) (.start g) (Nat.le_add_left _ _) (Together.start env other tick left right lx ly)
  exact ⟨log,code,a,b,by simpa using len,l0,r0,run⟩

#print axioms proofProgress
#print axioms proofLoop
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
