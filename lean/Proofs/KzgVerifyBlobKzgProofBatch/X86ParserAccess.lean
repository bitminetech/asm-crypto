import Proofs.KzgVerifyBlobKzgProofBatch.X86RowGate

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

theorem Active.stackEq (d : Active ctx l v entry i s) :
    s.regs.get .rsp - 8#64 = ctx.stack :=
  d.stack.trans d.ptr.symm

theorem Active.parentStack (d : Active ctx l v entry i s) :
    s.regs.get .rsp = ctx.stack + 8#64 := by
  rw [← d.stackEq,BitVec.sub_add_cancel]

structure ParserAccess (ctx : Context) (u : Cpu) : Prop
    extends BranchAccess ctx .commitment u where
  ready : Ready ctx.auth (next .commitment ctx.base u) (Parse.ops)
  can : canonical (Dispatch.target ctx.profile (Parse.call) ctx.base) = true
  push : PermittedAccesses ctx.auth (execute (Parse.ops) (next .commitment ctx.base u))
    (Calls.call ctx.profile (Parse.call)) (Calls.callPush (next .commitment ctx.base u))
  site : Crypto.Kzg.BlobToPoly.X86_64.BlobVerifierSite (Parse.target ctx.base)
    (Parse.launch ctx.profile ctx.base (next .commitment ctx.base u)) ctx.auth

theorem Active.parserEntry (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    {first point} (run : Validate.Stage (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false) ctx.profile ctx.base ctx.adx ctx.auth s first point u)
    (zero : u.regs.get .rax = 0) (grants : ParserAccess ctx u) :
    Parser ctx ((l.buffers v).layout v i).row (v.blobs[i]'d.lt) u := by
  have gate := grants.gate run.post.1 (point_live (ctx := ctx) run)
  have done := d.point false run
  have after := done.gate .commitment
  have room := setup.parseFrame (i := i)
  rw [← after.stack] at room
  refine ⟨gate,done.parentStack,?_,grants.site,d.toSource.parse run gate zero,?_⟩
  · have := after.stack
    refine ⟨grants.profile,(gate.run zero).2.1,grants.code,grants.entry,gate.live,
      grants.ready,grants.can,grants.push,
      after.index,after.tables.positions.blobs,after.tables.positions.scratch,room,?_,?_⟩
    · rw [PointArgs.sp,this]
      exact d.space.link
    · rw [PointArgs.sp,this]
      exact d.space.linkInput .blobs d.space.valid.blobs.inside
  · rw [PointArgs.sp,after.stack]
    exact d.space.linkScratch

#print axioms Active.stackEq
#print axioms Active.parentStack
#print axioms Active.parserEntry
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
