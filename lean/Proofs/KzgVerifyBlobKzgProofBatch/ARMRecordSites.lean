import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordAccess

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : State}
open Crypto.ARM64.Imported (BorrowEnvironment)

structure ScalarAccess (ctx : Context) (l : BlobRow) (y : Bool) (s : State) extends Installed ctx s where
  read : EncodeArgs.Granted y s
  ready : EncodeArgs.Resources ctx.parent (Serializer.target ctx.base) l.scratch
    (EncodeArgs.launch y ctx.profile ctx.base s)
  env : BorrowEnvironment ctx.parent (fun _ => True)
  fp : BitVec 32

def Inside.call (d : Inside ctx l v entry i (EncodeArgs.offset y) s)
    (a : ScalarAccess ctx ((l.buffers v).layout v i).row y s) (live : s.status = .Running) :
    Call ctx ((l.buffers v).layout v i).row y s := by
  refine ⟨⟨d.index,?_,d.ptr,a.profile,d.pc,a.code,live,a.read⟩,a.ready,a.env,a.fp⟩
  · cases y
    · exact d.tables.columns.zs
    · exact d.tables.columns.ys

structure RowAccess (ctx : Context) (l : Caller.Layout) (v : Input) (i : Nat) (s : State) where
  first : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) s
  point : ScalarAccess ctx ((l.buffers v).layout v i).row false (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments s)
  value : ∀ {j xs es t}, Leg ctx ((l.buffers v).layout v i).row false (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments s) j xs es t →
    ScalarAccess ctx ((l.buffers v).layout v i).row true t
  proof : ∀ {j k xs es ys fs t u}, Leg ctx ((l.buffers v).layout v i).row false (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments s) j xs es t →
    Leg ctx ((l.buffers v).layout v i).row true t k ys fs u → CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) u

def Cycle.sites (d : Cycle ctx l v entry i s) (g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (a : RowAccess ctx l v i (tested s)) :
    Sites ctx ((l.buffers v).layout v i).row (l.buffers v).commitments (l.buffers v).proofs
      (valid.key lt) (valid.proof lt) (tested s) := by
  have m : Movement ctx l v entry s (tested s) := testMovement g
  have front := d.toCurrent.advance m space held
  have h := d.key g lt a.first
  have key : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) (tested s)
      (copyLog ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) (tested s)) (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments (tested s)) :=
    ⟨valid.point lt false,h,rfl,rfl⟩
  have eq : s.readReg64 .x26 = BitVec.ofNat 64 i := by rw [← d.index];simp
  have point := afterTransfer front key (g.state.2.2.2.2.trans eq) space held
  refine ⟨valid.blob lt,valid.point lt false,valid.point lt true,(front.inputs.row valid lt).2.1,h,
    point.call a.point key.live,?_,?_⟩
  · intro j xs es t z
    have value : Inside ctx l v entry i (EncodeArgs.offset true) t := point.serialize z space held
    exact value.call (a.value z) z.live
  · intro j k xs es ys fs t u z y
    have value := point.serialize z space held
    have proof : Inside ctx l v entry i (Copy.Setup.offset true) u := value.serialize y space held
    exact ⟨(proof.inputs.row valid lt).2.2,proof.proofCopy (a.proof z y) y.live⟩

#print axioms Inside.call
#print axioms Cycle.sites
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
