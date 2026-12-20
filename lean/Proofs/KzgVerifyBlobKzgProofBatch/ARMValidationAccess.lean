import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectRestore
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectLink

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

open Crypto.KzgVerifyBlobKzgProofBatch.Image


structure AccessPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context)
    (l : Caller.Layout) (v : Input) (entry : State) where
  setup : Setup (Initial.records ctx parent) l v entry
  align : (entry.sp).toNat % 16 = 0
  sites : ∀ (start : Launch (Initial.records ctx parent) l v entry) {i s}, Reached ctx v (l.buffers v) (Initialize.first entry) i s →
    ∀ lt : i < v.blobs.size,
    RowAccess ctx ((l.buffers v).layout v i) (l.buffers v).proofs (v.blobs[i]'lt)
      (start.valid.key lt) (testState s)
  resume : ∀ {i s row u}, Reached ctx v (l.buffers v) (Initialize.first entry) i s →
    Turn ctx v (l.buffers v) i s row u .proof → u.readReg64 .x0 = 0 → BranchAccess ctx .proof u
  reject : ∀ {i s row u check}, Reached ctx v (l.buffers v) (Initialize.first entry) i s →
    Turn ctx v (l.buffers v) i s row u check → u.readReg64 .x0 ≠ 0 → RejectAccess ctx check u


def AccessPlan.validation (p : AccessPlan parent ctx l v entry)
    (start : Launch (Initial.records ctx parent) l v entry) (columns : Columns l v (Initialize.first entry))
    (ptr : ctx.stack = (frame entry).child) :
    Support (entry.readReg64 .lr) ctx v (l.buffers v) (Initialize.first entry) := by
  refine ⟨start.valid,first_stack start ptr,start.guard,?_,?_,?_,?_⟩
  · intro i s past lt
    exact past.sites p.setup start columns ptr p.align lt (p.sites start past lt)
  · intro i s row u past turn ok
    have d := past.active p.setup start columns ptr turn.lt
    exact turn.resume d ok (p.resume past turn ok)
  · intro i s row u check past turn bad
    exact turn.exitReady (past.active p.setup start columns ptr turn.lt) (p.reject past turn bad)
  · intro i s row u check past turn _
    exact past.linkSlot turn p.setup start ptr

#print axioms AccessPlan.validation
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
