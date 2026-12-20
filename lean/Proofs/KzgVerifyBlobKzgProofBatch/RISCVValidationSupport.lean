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

structure Support (parent : Crypto.Baseline.BorrowScope) (ticks : Nat → Nat) (ctx : Context) (v : Input) (w : Buffers) (entry : CPU) where
  valid : w.Valid v
  stack : ∀ {i s}, Reached ctx v w entry i s → s.reg 2#5 = ctx.stack
  guard : ∀ {i s}, Reached ctx v w entry i s →
    Guard .validate ctx.profile ctx.base i v.blobs.size s
  sites : ∀ {i s}, Reached ctx v w entry i s → ∀ lt : i < v.blobs.size,
    Sites parent (ticks i) ctx (w.layout v i) w.proofs v.blobs[i] (valid.key lt) (valid.proof lt) (testState s)
  returned : ∀ {i s row u check}, Reached ctx v w entry i s →
    Turn ctx v w i s row u check → u.reg 2#5 = ctx.stack
  success : ∀ {i s row u}, Reached ctx v w entry i s →
    Turn ctx v w i s row u .proof → u.reg 10#5 = 0 → Resume ctx v i u
  failure : ∀ {i s row u check}, Reached ctx v w entry i s →
    Turn ctx v w i s row u check → u.reg 10#5 ≠ 0 → Exit check ctx.profile ctx.base u

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : CPU}
    {parent : Crypto.Baseline.BorrowScope} {ticks : Nat → Nat}

theorem guard_same (a : Guard .validate ctx.profile ctx.base i v.blobs.size s) (b : Guard .validate ctx.profile ctx.base i v.blobs.size t)
    (stack : s.reg 2#5 = t.reg 2#5) : guardLog s = guardLog t := by
  have same := Loops.same_trace .validate s t
    (a.pc.trans b.pc.symm) stack
  exact same.1

theorem jump_same (a : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base u))
    (b : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base z))
    (stack : u.reg 2#5 = z.reg 2#5) : jumpLog (next .proof ctx.base u) = jumpLog (next .proof ctx.base z) := by
  have same := Loops.same_trace .validate (next .proof ctx.base u) (next .proof ctx.base z)
    (a.pc.trans b.pc.symm) stack
  exact same.2

theorem Support.progress (h : Support parent ticks ctx v w entry) (g : Support parent ticks ctx v w other)
    (left : Reached ctx v w entry i s) (right : Reached ctx v w other i t) (lt : i < v.blobs.size) :
    ∃ row u z check, Turn ctx v w i s row u check ∧ Turn ctx v w i t row z check ∧ u.reg 10#5 = z.reg 10#5 := by
  obtain ⟨row,u,z,check,one,two,same⟩ := (h.sites left lt).pair (g.sites right lt)
  exact ⟨row,u,z,check,⟨h.valid,lt,h.guard left,one⟩,⟨g.valid,lt,g.guard right,two⟩,same⟩

#print axioms guard_same
#print axioms jump_same
#print axioms Support.progress
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
