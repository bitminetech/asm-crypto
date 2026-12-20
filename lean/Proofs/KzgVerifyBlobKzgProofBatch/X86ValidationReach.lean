import Proofs.KzgVerifyBlobKzgProofBatch.X86RowSites

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


structure Resume (ctx : Context) (v : Input) (w : Buffers) (i : Nat) (u : Cpu) : Prop where
  gate : Gate .proof ctx.profile ctx.base ctx.adx ctx.auth u
  jump : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth (next .proof ctx.base u)
  valid : (⟨Loops.addr (next .proof ctx.base u),8⟩ : Region).Valid
  free : (⟨Loops.addr (next .proof ctx.base u),8⟩ : Region).Disjoint w.scratch

inductive Reached (ctx : Context) (v : Input) (w : Buffers) (entry : Cpu) : Nat → Cpu → Prop where
  | first : Reached ctx v w entry 0 entry
  | step {i s row u} (past : Reached ctx v w entry i s)
      (turn : Turn ctx v w i s row u .proof) (ok : u.regs.get .rax = 0)
      (resume : Resume ctx v w i u) :
      Reached ctx v w entry (i+1) (backState (next .proof ctx.base u))

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : Cpu}

theorem Reached.guard (h : Reached ctx v w entry i s)
    (first : Guard .validate ctx.profile ctx.base 0 v.blobs.size ctx.adx ctx.auth entry) : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s := by
  cases h with
  | first => exact first
  | step _ turn _ resume =>
    have jump := resume.jump
    obtain ⟨pc,stack,count,row⟩ := jump.state turn.lt
    have size := (congrArg BitVec.toNat count).trans jump.count
    refine ⟨jump.profile,pc,row,size,jump.run.keeps_code jump.entry jump.code,
      jump.entry,?_,?_,?_⟩
    · unfold Loops.Counter Loops.addr
      rw [backState,stack]
      exact jump.data
    · rw [backState,Loops.advance _ _ jump.live jump.canonicalPC,Loops.increased _ jump.live]
      exact jump.live
    · rw [backState,pc,← first.pc]
      exact first.canonicalPC

#print axioms Reached.guard
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
