import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordAccess

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : CPU}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

structure ScalarAccess (ctx : Context) (l : BlobRow) (y : Bool) (s : CPU) extends Installed ctx s where
  read : (Access.read (s.reg 2 + 40) .double).permitted s.mem = true
  ready : EncodeArgs.Resources ctx.parent (Serializer.target ctx.base) l.scratch
    (EncodeArgs.launch y ctx.profile ctx.base s)
  env : MemorySchedule ctx.parent.protected
  machine : Machine
  ram : ∀ q, ctx.parent.protected q → RAMWindow q 1
  board : ScalarBoard machine
  initial : StateAgrees machine (EncodeArgs.launch y ctx.profile ctx.base s)
  scheduled : ∀ b : Image, ScheduledCode env b.bytes (b.address (Serializer.target ctx.base))
    (EncodeArgs.launch y ctx.profile ctx.base s)

def Inside.call (d : Inside ctx l v entry i (EncodeArgs.offset y) s)
    (a : ScalarAccess ctx ((l.buffers v).layout v i).row y s) :
    Call ctx ((l.buffers v).layout v i).row y s := by
  refine ⟨⟨d.index,?_,d.ptr,a.profile,d.pc,a.code,a.entry,a.read⟩,a.ready,a.env,a.machine,a.ram,a.board,a.initial,a.scheduled⟩
  · cases y
    · exact d.tables.columns.zs
    · exact d.tables.columns.ys

structure RowAccess (ctx : Context) (l : Caller.Layout) (v : Input) (i : Nat) (s : CPU) where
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
  have eq : Loops.index .transcript s = BitVec.ofNat 64 i := by rw [← d.index];simp
  have point := afterTransfer front key (g.state.2.2.2.2.trans eq) space held
  refine ⟨valid.blob lt,valid.point lt false,valid.point lt true,(front.inputs.row valid lt).2.1,h,
    point.call a.point,?_,?_⟩
  · intro j xs es t z
    have value : Inside ctx l v entry i (EncodeArgs.offset true) t := point.serialize z space held
    exact value.call (a.value z)
  · intro j k xs es ys fs t u z y
    have value := point.serialize z space held
    have proof : Inside ctx l v entry i (Copy.Setup.offset true) u := value.serialize y space held
    exact ⟨(proof.inputs.row valid lt).2.2,proof.proofCopy (a.proof z y)⟩

#print axioms Inside.call
#print axioms Cycle.sites
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
