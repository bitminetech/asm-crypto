import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowGate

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

theorem Active.stackEq (d : Active ctx l v entry i s) :
    s.sp = ctx.stack :=
  d.stack.trans d.ptr.symm

theorem Active.parentStack (d : Active ctx l v entry i s) :
    s.sp = ctx.stack := d.stackEq

structure ParserAccess (ctx : Context) (u : State) : Prop
    extends BranchAccess ctx .commitment u where
  site : Crypto.Kzg.BlobToPoly.ARM64.BlobVerifierSite (Parse.target ctx.base)
    (Parse.launch ctx.profile ctx.base (next .commitment ctx.base u))

theorem Active.parserEntry (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    {first point} (run : Validate.Stage (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false) ctx.profile ctx.base s first point u)
    (zero : u.readReg64 .x0 = 0) (grants : ParserAccess ctx u) :
    Parser ctx ((l.buffers v).layout v i).row (v.blobs[i]'d.lt) u := by
  have gate := grants.gate run.post.1 (point_live (ctx := ctx) run)
  have done := d.point false run
  have after := done.gate .commitment
  have room := setup.parseFrame (i := i)
  rw [← after.stack] at room
  refine ⟨gate,done.parentStack,?_,grants.site,d.toSource.parse run gate zero⟩
  refine ⟨grants.profile,(gate.run zero).2.1,grants.code,gate.live,
    after.index,after.tables.positions.blobs,after.tables.positions.scratch,room⟩

#print axioms Active.stackEq
#print axioms Active.parentStack
#print axioms Active.parserEntry
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
