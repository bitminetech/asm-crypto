import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvaluatorAccess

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

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}

open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.RISCV64 (Access)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.KzgValidateG1.RISCV64 (scopeAt)
variable {tick : Nat}

structure PointAccess (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (r : PointRow) (proof : Bool) (s : CPU) where
  actual : CPU
  start : Validate.Start r ctx.profile ctx.base actual
  ambient : Ambient parent
  tick : Nat
  machine : Machine
  inside : Included (scopeAt (Validate.target ctx.base) (PointArgs.launch proof ctx.profile ctx.base actual)) parent
  live : Live parent machine (PointArgs.launch proof ctx.profile ctx.base s) (PointArgs.launch proof ctx.profile ctx.base actual)
  site : PointSite (Validate.target ctx.base)
    (PointArgs.launch proof ctx.profile ctx.base actual)

def Reached.keyDecoder (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child)
    (lt : i < v.blobs.size)
    (g : PointAccess parent ctx (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false) false (testState s)) :
    Validate.Decoder (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false)
      ctx.profile ctx.base ctx.stack (start.valid.key lt) (testState s) := by
  have cursor := past.cursor h start columns ptr
  have first := first_stack start ptr
  have eq := start.stack.symm.trans first
  rw [← eq]
  exact cursor.key h start.valid lt g.actual g.start g.site g.ambient g.tick g.machine g.inside g.live

def Active.proofDecoder (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    (image : Installed ctx s)
    (pc : s.pc = ctx.base + BitVec.ofNat 64 (PointArgs.offset true))
    (g : PointAccess parent ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) true s) :
    Validate.Decoder (((l.buffers v).layout v i).row.point (l.buffers v).proofs true)
      ctx.profile ctx.base ctx.stack (d.valid.proof d.lt) s := by
  have room := setup.pointFrame (i := i) true
  rw [← d.stack] at room
  have pg : l.work + 532488#64 + 144#64 * BitVec.ofNat 64 v.blobs.size =
      (((l.buffers v).layout v i).row.point (l.buffers v).proofs true).array.base := by
    change _ = l.work + BitVec.ofNat 64 (8 + (532480 + 144 * v.blobs.size))
    rw [← Nat.add_assoc,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  have start : Validate.Start (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) ctx.profile ctx.base s :=
    ⟨image.profile,pc,image.code.bytes,image.entry,
      d.index,d.tables.positions.proofs,d.tables.positions.pg.trans pg,room⟩
  have data := (d.inputs.row d.valid d.lt).2.2
  exact ⟨start,d.valid.point d.lt true,d.parentStack,data,g.actual,g.start,g.site,
    parent,g.ambient,g.tick,g.machine,g.inside,g.live⟩

#print axioms Reached.keyDecoder
#print axioms Active.proofDecoder
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
