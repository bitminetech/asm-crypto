import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvaluatorAccess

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

open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)

structure PointAccess (ctx : Context) (proof : Bool) (s : State) : Prop where
  read : PointArgs.Readable proof s
  site : PointSite (Validate.target ctx.base)
    (PointArgs.launch proof ctx.profile ctx.base s)

def Reached.keyDecoder (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child)
    (lt : i < v.blobs.size)
    (g : PointAccess ctx false (testState s)) :
    Validate.Decoder (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false)
      ctx.profile ctx.base ctx.stack (start.valid.key lt) (testState s) := by
  have cursor := past.cursor h start columns ptr
  have first := first_stack start ptr
  have eq := start.stack.symm.trans first
  have read : PointArgs.Readable false s := by
    have ok := g.read
    unfold PointArgs.Readable testState at ok
    rw [Loops.branch] at ok
    exact ok
  rw [← eq]
  exact cursor.key h start.valid lt read g.site

def Active.proofDecoder (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    (image : Installed ctx s)
    (pc : s.pc = ctx.base + BitVec.ofNat 64 (PointArgs.offset true)) (live : s.status = .Running)
    (g : PointAccess ctx true s) :
    Validate.Decoder (((l.buffers v).layout v i).row.point (l.buffers v).proofs true)
      ctx.profile ctx.base ctx.stack (d.valid.proof d.lt) s := by
  have room := setup.pointFrame (i := i) true
  rw [← d.stack] at room
  have pg : l.work + 532488#64 + 144#64 * BitVec.ofNat 64 v.blobs.size =
      (((l.buffers v).layout v i).row.point (l.buffers v).proofs true).array.base := by
    change _ = l.work + BitVec.ofNat 64 (8 + (532480 + 144 * v.blobs.size))
    rw [← Nat.add_assoc,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  have start : Validate.Start (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) ctx.profile ctx.base s :=
    ⟨image.profile,pc,image.code,live,g.read,
      d.index,d.tables.positions.proofs,d.tables.positions.pg.trans pg,room⟩
  have data := (d.inputs.row d.valid d.lt).2.2
  exact ⟨start,d.valid.point d.lt true,d.parentStack,data,g.site⟩

#print axioms Reached.keyDecoder
#print axioms Active.proofDecoder
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
