import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowSites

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


structure Resume (ctx : Context) (v : Input) (i : Nat) (u : State) : Prop where
  gate : Gate .proof ctx.profile ctx.base u
  jump : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base u)

inductive Reached (ctx : Context) (v : Input) (w : Buffers) (entry : State) : Nat → State → Prop where
  | first : Reached ctx v w entry 0 entry
  | step {i s row u} (past : Reached ctx v w entry i s)
      (turn : Turn ctx v w i s row u .proof) (ok : u.readReg64 .x0 = 0)
      (resume : Resume ctx v i u) :
      Reached ctx v w entry (i+1) (backState (next .proof ctx.base u))

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : State}

theorem backGuard (jump : Back .validate ctx.profile ctx.base i v.blobs.size s)
    (lt : i < v.blobs.size) :
    Guard .validate ctx.profile ctx.base (i+1) v.blobs.size (backState s) := by
  have adv := jump.state lt
  have size := (congrArg BitVec.toNat adv.2.2.1).trans jump.count
  refine ⟨jump.profile,adv.1,adv.2.2.2,size,?_,?_⟩
  · rw [backState,Loops.advance]
    exact jump.code
  · rw [backState,Loops.advance]
    exact jump.live

#print axioms backGuard

theorem Reached.guard (h : Reached ctx v w entry i s)
    (first : Guard .validate ctx.profile ctx.base 0 v.blobs.size entry) : Guard .validate ctx.profile ctx.base i v.blobs.size s := by
  cases h with
  | first => exact first
  | step _ turn _ resume => exact backGuard (ctx := ctx) (v := v) resume.jump turn.lt

#print axioms Reached.guard
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
