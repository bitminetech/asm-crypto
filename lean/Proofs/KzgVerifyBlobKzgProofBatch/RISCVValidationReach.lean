import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowSites

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


structure Resume (ctx : Context) (v : Input) (i : Nat) (u : CPU) : Prop where
  gate : Gate .proof ctx.profile ctx.base u
  jump : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base u)

inductive Reached (ctx : Context) (v : Input) (w : Buffers) (entry : CPU) : Nat → CPU → Prop where
  | first : Reached ctx v w entry 0 entry
  | step {i s row u} (past : Reached ctx v w entry i s)
      (turn : Turn ctx v w i s row u .proof) (ok : u.reg 10#5 = 0)
      (resume : Resume ctx v i u) :
      Reached ctx v w entry (i+1) (backState (next .proof ctx.base u))

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : CPU}

theorem Reached.guard (h : Reached ctx v w entry i s)
    (first : Guard .validate ctx.profile ctx.base 0 v.blobs.size entry) : Guard .validate ctx.profile ctx.base i v.blobs.size s := by
  cases h with
  | first => exact first
  | step _ turn _ resume =>
    have jump := resume.jump
    obtain ⟨pc,stack,count,row⟩ := jump.state turn.lt
    have size := (congrArg BitVec.toNat count).trans jump.count
    have code := Placed.keeps_code jump.run jump.code jump.entry
    exact ⟨jump.profile,pc,row,size,code.1,code.2,⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩⟩

#print axioms Reached.guard
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
