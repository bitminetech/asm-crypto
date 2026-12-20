import Proofs.KzgVerifyBlobKzgProofBatch.X86RowAccess
import Proofs.KzgVerifyBlobKzgProofBatch.X86RejectRestore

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


structure AccessPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context)
    (l : Caller.Layout) (v : Input) (entry : Cpu) where
  setup : Setup (Initial.records ctx parent) l v entry
  align : (entry.regs.get .rsp).toNat % 16 = 8
  slot : Caller.ReturnSlot l v (frame entry)
  backPC : canonical (ctx.base + BitVec.ofNat 64 (x86Site .validate).offset) = true
  sites : ∀ (start : Launch (Initial.records ctx parent) l v entry) {i s}, Reached ctx v (l.buffers v) (Initialize.first entry) i s →
    ∀ lt : i < v.blobs.size,
    RowAccess ctx ((l.buffers v).layout v i) (l.buffers v).proofs (v.blobs[i]'lt)
      (start.valid.key lt) (testState s)
  resume : ∀ {i s row u}, Reached ctx v (l.buffers v) (Initialize.first entry) i s →
    Turn ctx v (l.buffers v) i s row u .proof → u.regs.get .rax = 0 → BranchAccess ctx .proof u
  reject : ∀ {i s row u check}, Reached ctx v (l.buffers v) (Initialize.first entry) i s →
    Turn ctx v (l.buffers v) i s row u check → u.regs.get .rax ≠ 0 → RejectAccess ctx check u


def AccessPlan.validation (p : AccessPlan parent ctx l v entry)
    (start : Launch (Initial.records ctx parent) l v entry) (columns : Columns l v (Initialize.first entry))
    (ptr : ctx.stack = (frame entry).child) :
    Support ctx v (l.buffers v) (Initialize.first entry) := by
  refine ⟨start.valid,first_stack start ptr,start.guard,?_,?_,?_⟩
  · intro i s past lt
    exact past.sites p.setup start columns ptr p.align lt (p.sites start past lt)
  · intro i s row u past turn ok
    have d := past.active p.setup start columns ptr turn.lt
    have grant := p.resume past turn ok
    have stack := past.stack (first_stack start ptr)
    have pos := (turn.stack stack).trans stack.symm
    have counter : Loops.Counter ctx.auth u := by
      unfold Loops.Counter Loops.addr
      rw [pos]
      exact turn.guard.data
    apply turn.resume d ok grant counter
    obtain ⟨_,pc,live⟩ := turn.exit d
    rw [((grant.gate pc live).run ok).2.1,BitVec.add_assoc]
    exact p.backPC
  · intro i s row u check past turn bad
    exact turn.exitReady (past.active p.setup start columns ptr turn.lt) (p.reject past turn bad)
      (past.canonicalLink turn p.setup start ptr p.slot)

#print axioms AccessPlan.validation
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
