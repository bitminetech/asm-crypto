import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationStack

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


structure Support (ctx : Context) (v : Input) (w : Buffers) (entry : Cpu) where
  valid : w.Valid v
  initial : entry.regs.get .rsp = (ctx.stack + 8#64)
  first : Guard .validate ctx.profile ctx.base 0 v.blobs.size ctx.adx ctx.auth entry
  sites : ∀ {i s}, Reached ctx v w entry i s → ∀ lt : i < v.blobs.size,
    Sites ctx (w.layout v i) w.proofs v.blobs[i] (valid.key lt) (valid.proof lt) (testState s)
  success : ∀ {i s row u}, Reached ctx v w entry i s →
    Turn ctx v w i s row u .proof → u.regs.get .rax = 0 → Resume ctx v w i u
  failure : ∀ {i s row u check}, Reached ctx v w entry i s →
    Turn ctx v w i s row u check → u.regs.get .rax ≠ 0 → Exit check ctx.profile ctx.base ctx.adx ctx.auth u

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : Cpu}


theorem Support.stack (h : Support ctx v w entry) (past : Reached ctx v w entry i s) :
    s.regs.get .rsp = (ctx.stack + 8#64) := past.stack h.initial

theorem Support.guard (h : Support ctx v w entry) (past : Reached ctx v w entry i s) :
    Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s := past.guard h.first

theorem Support.returned (h : Support ctx v w entry) {row check} (past : Reached ctx v w entry i s)
    (turn : Turn ctx v w i s row u check) : u.regs.get .rsp = (ctx.stack + 8#64) :=
  turn.stack (h.stack past)

theorem guard_same (a : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) (b : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : guardLog s = guardLog t := by
  have same := Loops.public_logs .validate s t a.live b.live
    (a.pc.trans b.pc.symm) stack
  exact same.1

theorem jump_same (a : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth (next .proof ctx.base u))
    (b : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth (next .proof ctx.base z))
    (stack : u.regs.get .rsp = z.regs.get .rsp) : jumpLog (next .proof ctx.base u) = jumpLog (next .proof ctx.base z) := by
  have same := Loops.public_logs .validate (next .proof ctx.base u) (next .proof ctx.base z) a.live b.live
    (a.pc.trans b.pc.symm) stack
  exact same.2

theorem Support.progress (h : Support ctx v w entry) (g : Support ctx v w other)
    (left : Reached ctx v w entry i s) (right : Reached ctx v w other i t) (lt : i < v.blobs.size) :
    ∃ row u z check, Turn ctx v w i s row u check ∧ Turn ctx v w i t row z check ∧ u.regs.get .rax = z.regs.get .rax := by
  obtain ⟨row,u,z,check,one,two,same⟩ := (h.sites left lt).pair (g.sites right lt)
  exact ⟨row,u,z,check,⟨h.valid,lt,h.guard left,one⟩,⟨g.valid,lt,g.guard right,two⟩,same⟩

#print axioms Support.stack
#print axioms Support.guard
#print axioms Support.returned
#print axioms guard_same
#print axioms jump_same
#print axioms Support.progress
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
