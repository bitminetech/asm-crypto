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

structure Support (link : Address) (ctx : Context) (v : Input) (w : Buffers) (entry : State) where
  valid : w.Valid v
  stack : ∀ {i s}, Reached ctx v w entry i s → s.sp = ctx.stack
  guard : ∀ {i s}, Reached ctx v w entry i s →
    Guard .validate ctx.profile ctx.base i v.blobs.size s
  sites : ∀ {i s}, Reached ctx v w entry i s → ∀ lt : i < v.blobs.size,
    Sites ctx (w.layout v i) w.proofs v.blobs[i] (valid.key lt) (valid.proof lt) (testState s)
  returned : ∀ {i s row u check}, Reached ctx v w entry i s →
    Turn ctx v w i s row u check → u.sp = ctx.stack
  success : ∀ {i s row u}, Reached ctx v w entry i s →
    Turn ctx v w i s row u .proof → u.readReg64 .x0 = 0 → Resume ctx v i u
  failure : ∀ {i s row u check}, Reached ctx v w entry i s →
    Turn ctx v w i s row u check → u.readReg64 .x0 ≠ 0 → Exit check ctx.profile ctx.base u
  linkSlot : ∀ {i s row u check}, Reached ctx v w entry i s →
    Turn ctx v w i s row u check → u.readReg64 .x0 ≠ 0 →
    u.mem.read64 (Crypto.Kzg.BatchImages.ARM64.frameBase .blob u + 8#64) = link

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : State}
    {link : Address}

theorem guard_same (a : Guard .validate ctx.profile ctx.base i v.blobs.size s) (b : Guard .validate ctx.profile ctx.base i v.blobs.size t)
    (stack : s.sp = t.sp) : guardLog s = guardLog t := by
  have same := Loops.same_trace .validate s t
    (a.pc.trans b.pc.symm) stack
    (BitVec.eq_of_toNat_eq (a.row.trans b.row.symm)) (BitVec.eq_of_toNat_eq (a.count.trans b.count.symm))
  exact same.1

theorem jump_same (a : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base u))
    (b : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base z))
    (stack : u.sp = z.sp) : jumpLog (next .proof ctx.base u) = jumpLog (next .proof ctx.base z) := by
  have same := Loops.same_trace .validate (next .proof ctx.base u) (next .proof ctx.base z)
    (a.pc.trans b.pc.symm) stack
    (BitVec.eq_of_toNat_eq (a.row.trans b.row.symm)) (BitVec.eq_of_toNat_eq (a.count.trans b.count.symm))
  exact same.2

theorem Support.progress (h : Support link ctx v w entry) (g : Support link ctx v w other)
    (left : Reached ctx v w entry i s) (right : Reached ctx v w other i t) (lt : i < v.blobs.size) :
    ∃ row u z check, Turn ctx v w i s row u check ∧ Turn ctx v w i t row z check ∧ u.readReg64 .x0 = z.readReg64 .x0 := by
  obtain ⟨row,u,z,check,one,two,same⟩ := (h.sites left lt).pair (g.sites right lt)
  exact ⟨row,u,z,check,⟨h.valid,lt,h.guard left,one⟩,⟨g.valid,lt,g.guard right,two⟩,same⟩

#print axioms guard_same
#print axioms jump_same
#print axioms Support.progress
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
