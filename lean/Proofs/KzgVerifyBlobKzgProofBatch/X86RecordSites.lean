import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordAccess

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : Cpu}
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure ScalarAccess (ctx : Context) (l : BlobRow) (y : Bool) (s : Cpu) extends Installed ctx s where
  access : Ready ctx.auth s (EncodeArgs.ops y)
  can : canonical (Dispatch.target ctx.profile (EncodeArgs.call y) ctx.base) = true
  push : PermittedAccesses ctx.auth (execute (EncodeArgs.ops y) s)
    (Calls.call ctx.profile (EncodeArgs.call y)) (Calls.callPush s)
  ready : EncodeArgs.Resources ctx.parent (Serializer.target ctx.base) l.scratch
    (EncodeArgs.launch y ctx.profile ctx.base s) ctx.auth
  env : Crypto.X86_64.Environment ctx.parent

def Inside.call (d : Inside ctx l v entry i (EncodeArgs.offset y) s)
    (space : Caller.Space l v (frame entry)) (a : ScalarAccess ctx ((l.buffers v).layout v i).row y s) (live : s.ms = none) :
    Call ctx ((l.buffers v).layout v i).row y s := by
  refine ⟨⟨d.index,?_,d.ptr,a.profile,d.pc,a.code,a.entry,live,a.access,a.can,a.push,?_,?_⟩,a.ready,a.env⟩
  · cases y
    · exact d.tables.columns.zs
    · exact d.tables.columns.ys
  · rw [PointArgs.sp,d.stack]
    exact space.link
  · rw [PointArgs.sp,d.stack]
    exact space.linkScratch

structure RowAccess (ctx : Context) (l : Caller.Layout) (v : Input) (i : Nat) (s : Cpu) where
  first : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) s
  point : ScalarAccess ctx ((l.buffers v).layout v i).row false (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments s)
  value : ∀ {j xs es t}, Leg ctx ((l.buffers v).layout v i).row false (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments s) j xs es t →
    ScalarAccess ctx ((l.buffers v).layout v i).row true t
  proof : ∀ {j k xs es ys fs t u}, Leg ctx ((l.buffers v).layout v i).row false (afterKey ((l.buffers v).layout v i).row (l.buffers v).commitments s) j xs es t →
    Leg ctx ((l.buffers v).layout v i).row true t k ys fs u → CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) u

def Cycle.sites (d : Cycle ctx l v entry i s) (g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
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
  have eq : Loops.index s = BitVec.ofNat 64 i := by rw [← d.index];simp
  have point := afterTransfer front key (g.state.2.2.2.2.trans eq) space held
  refine ⟨valid.blob lt,valid.point lt false,valid.point lt true,(front.inputs.row valid lt).2.1,h,
    point.call space a.point key.live,?_,?_⟩
  · intro j xs es t z
    have value : Inside ctx l v entry i (EncodeArgs.offset true) t := point.serialize z space held
    exact value.call space (a.value z) z.live
  · intro j k xs es ys fs t u z y
    have value := point.serialize z space held
    have proof : Inside ctx l v entry i (Copy.Setup.offset true) u := value.serialize y space held
    exact ⟨(proof.inputs.row valid lt).2.2,proof.proofCopy (a.proof z y) y.live⟩

#print axioms Inside.call
#print axioms Cycle.sites
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
