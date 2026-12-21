import Proofs.KzgVerifyCellKzgProofBatch.RISCVKeyStepFlow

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


open Commitments (Loop Active Reach Supply allowance Round Journal spent spent_append)
variable {rs : List Round}

theorem keyProgress
    (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (one : Supply ctx.place l v u first) (two : Supply ctx.place l v w second)
    (same : stack u = stack w) (fuel : Nat)
    (h : Reach ctx.place l v u first rs p s)
    (g : Reach ctx.place l v w second rs p t)
    (enough : v.commitments.size ≤ p.size + fuel)
    (prior : Together ctx child env other tick m first x n second y (rs.flatMap keyLog) s t) :
    ∃ log code a b, Journal.length log ≤ spent rs + fuel * allowance ctx.place v.commitments.size + 1 ∧
      Loop ctx.place l v u first log code a ∧ Loop ctx.place l v w second log code b ∧
      Together ctx child env other tick m first x n second y (journal log) a b := by
  induction fuel generalizing rs p s t with
  | zero =>
    have ge : ¬p.size < v.commitments.size := by omega
    obtain ⟨log,l0,r0,count,done,_⟩ := h.active.here.pairedExit g.active.here ge
    refine ⟨⟨rs,log⟩,some p,_,_,?_,.complete h done l0,.complete g done r0,prior.finish l0 r0⟩
    simp [Journal.length,count]
  | succ fuel ih =>
    by_cases lt : p.size < v.commitments.size
    · obtain ⟨_,_,_,_,va,vb⟩ := prior
      obtain ⟨r,signal,out,last,bound,pa,pb,both⟩ := keyStep accept cover one two h g same lt
        va.rights vb.rights env other _ va.live vb.live
      have more : Together ctx child env other tick m first x n second y
          ((rs ++ [r]).flatMap keyLog) out last := by
        simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
          using Together.append va vb both
      rw [Nat.succ_mul]
      cases signal with
      | none =>
        refine ⟨⟨rs ++ [r],[]⟩,none,out,last,?_,.error h pa,.error g pb,?_⟩
        · simp only [Journal.length,spent_append,List.length_nil]
          omega
        · change Together _ _ _ _ _ _ _ _ _ _ _ (((rs ++ [r]).flatMap keyLog) ++ []) out last
          rw [List.append_nil]
          exact more
      | some key =>
        have size := (p.growth key).2.2
        obtain ⟨log,code,a,b,len,l0,r0,tail⟩ :=
          ih (h.append pa) (g.append pb) (by omega) more
        simp only [spent_append] at len
        exact ⟨log,code,a,b,by omega,l0,r0,tail⟩
    · obtain ⟨log,code,a,b,len,l0,r0,tail⟩ := ih h g (by omega) prior
      rw [Nat.succ_mul]
      exact ⟨log,code,a,b,by omega,l0,r0,tail⟩

theorem keyLoop (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (one : Supply ctx.place l v u first) (two : Supply ctx.place l v w second)
    (same : stack u = stack w)
    (h : Active ctx.place l v u .empty first) (g : Active ctx.place l v w .empty second)
    (left : Rights ctx first) (right : Rights ctx second)
    (env other : Ambient ctx.parent) (tick : Nat) (lx : Live ctx.parent m first x) (ly : Live ctx.parent n second y) :
    ∃ log code a b, Journal.length log ≤ v.commitments.size * allowance ctx.place v.commitments.size + 1 ∧
      Loop ctx.place l v u first log code a ∧ Loop ctx.place l v w second log code b ∧
      Together ctx child env other tick m first x n second y (journal log) a b := by
  obtain ⟨log,code,a,b,len,l0,r0,run⟩ := keyProgress accept cover one two same v.commitments.size
    (.init h) (.init g) (Nat.le_add_left _ _) (Together.start env other tick left right lx ly)
  exact ⟨log,code,a,b,by simpa [spent] using len,l0,r0,run⟩

#print axioms keyProgress
#print axioms keyLoop
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
