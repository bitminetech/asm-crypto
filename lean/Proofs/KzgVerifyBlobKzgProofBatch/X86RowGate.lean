import Proofs.KzgVerifyBlobKzgProofBatch.X86TurnExit
import Proofs.KzgVerifyBlobKzgProofBatch.X86ReturnWords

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

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}

open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

structure Installed (ctx : Context) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  code : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth

structure BranchAccess (ctx : Context) (check : Check) (s : Cpu) : Prop extends Installed ctx s where
  target : canonical (s.rip + (x86Failure check).delta) = true

structure RejectAccess (ctx : Context) (check : Check) (s : Cpu) : Prop
    extends BranchAccess ctx check s where
  grants : Ready ctx.auth (Reject.tested check s) (Reject.exitOps check)

theorem BranchAccess.gate (a : BranchAccess ctx check s)
    (pc : s.rip = ctx.base + BitVec.ofNat 64 (x86Failure check).pc) (live : s.ms = none) :
    Gate check ctx.profile ctx.base ctx.adx ctx.auth s :=
  ⟨a.profile,pc,a.code,a.entry,live,a.target⟩

theorem Turn.resume (turn : Turn ctx v (l.buffers v) i s row u .proof)
    (d : Active ctx l v entry i (testState s)) (zero : u.regs.get .rax = 0)
    (a : BranchAccess ctx .proof u)
    (counter : Loops.Counter ctx.auth u)
    (canonicalPC : canonical ((next .proof ctx.base u).rip + (x86Site .validate).backDelta) = true) :
    Resume ctx v (l.buffers v) i u := by
  obtain ⟨atEnd,pos,live⟩ := turn.exit d
  have gate := a.gate pos live
  have after := atEnd.gate .proof
  have pc := (gate.run zero).2.1
  refine ⟨gate,⟨a.profile,pc,after.indices.1,after.indices.2,a.code,a.entry,counter,live,
    canonicalPC⟩,after.counter.1,after.counter.2⟩

theorem Reached.canonicalLink (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (turn : Turn ctx v (l.buffers v) i s row u check)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child) (slot : Caller.ReturnSlot l v (frame entry)) :
    canonical (u.mem.readSize .q (u.regs.get .rsp + 104#64 + 48#64)) = true := by
  have stack := past.stack (first_stack start ptr)
  have held := (past.effect h start ptr).trans
    ((turn.effect h.space stack ptr).unpublished h.space (Initialize.split h.space.room))
  have pc := held.returnWord h.space.room slot
  have base : u.regs.get .rsp + 104#64 + 48#64 = entry.regs.get .rsp := by
    rw [turn.stack stack,ptr]
    change entry.regs.get .rsp - 152#64 - 8#64 + 8#64 + 104#64 + 48#64 = _
    bv_omega
  rw [base,byteView_read64]
  exact (congrArg canonical pc).trans (by rw [← byteView_read64]; exact h.rights.target)

#print axioms Reached.canonicalLink
theorem Turn.exitReady (turn : Turn ctx v (l.buffers v) i s row u check)
    (d : Active ctx l v entry i (testState s)) (a : RejectAccess ctx check u)
    (link : canonical (u.mem.readSize .q (u.regs.get .rsp + 104#64 + 48#64)) = true) :
    Exit check ctx.profile ctx.base ctx.adx ctx.auth u := by
  obtain ⟨_,pc,live⟩ := turn.exit d
  exact ⟨a.gate pc live,a.grants,link⟩

#print axioms BranchAccess.gate
#print axioms Turn.resume
#print axioms Turn.exitReady
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
