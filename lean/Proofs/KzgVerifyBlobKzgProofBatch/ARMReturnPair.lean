import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnState

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : State}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image


variable {log : Initial.Trace} {tr : Decision.Trace} {f : State}


structure Plan (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : State) where
  stages : DecisionPlan parent ctx rom l v time entry
  exit : ∀ {e log a u tr z}, ToReturn parent ctx rom l v time entry e log a u tr z → ExitGrant (records ctx parent) z

theorem Plan.pair (p : Plan parent ctx rom l v time entry)
    (q : Plan parent ctx rom l v time s) (sameStack : entry.sp = s.sp) (sameLink : entry.readReg64 .lr = s.readReg64 .lr)
    (ptr : ctx.stack = (frame entry).child) :
    ∃ xs i j, Complete parent ctx rom l v time entry xs i ∧ Complete parent ctx rom l v time s xs j := by
  rcases p.stages.pair q.stages sameStack sameLink ptr with
    ⟨xs,i,j,left,right⟩ | ⟨e,log,a,u,t,tr,z,f,left,right⟩
  · exact ⟨xs,i,j,left.complete,right.complete⟩
  have ptr' : ctx.stack = (frame s).child := by
    rw [ptr]
    simp [Initialize.frame,sameStack]
  have stack : z.sp = f.sp := by
    rw [left.stack,right.stack,← ptr,← ptr']
  have one := left.exit (p.exit left)
  have two := right.exit (q.exit right)
  have same := one.trace two stack
    ((left.link p.stages).trans (sameLink.trans (right.link q.stages).symm))
  refine ⟨_,_,Success.cpu f,left.complete p.stages ptr one,?_⟩
  rw [same]
  exact right.complete q.stages ptr' two

theorem Complete.observed {xs} (h : Complete parent ctx rom l v time entry xs u) :
    Journey.Observed parent ctx rom v (l.buffers v) l.settings l.valid time entry xs.observations u ∧
    xs.observations.length ≤ Journey.limit parent ctx (l.buffers v) v.blobs.size :=
  ⟨⟨xs,h.run,rfl⟩,xs.observationCount.le.trans h.bound⟩

#print axioms Plan.pair
#print axioms Complete.observed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
