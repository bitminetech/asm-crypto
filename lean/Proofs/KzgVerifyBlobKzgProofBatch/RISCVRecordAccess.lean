import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordInside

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

structure Installed (ctx : Context) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  code : Placed.Installed ctx.profile ctx.base s
  entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s

structure GuardAccess (ctx : Context) (s : CPU) : Prop extends Installed ctx s where
  counter : Loops.Counter .transcript s

structure CopyAccess (ctx : Context) (r : PointRow) (s : CPU) : Prop extends Installed ctx s where
  access : DataGrants ((Copy.Setup.ops r.proof).map core) s
  read : ∀ i < 6, s.mem.canRead (r.source.base + BitVec.ofNat 64 (8 * i)) 8 = true
  write : ∀ i < 6, s.mem.canWrite ((Transcript.dest r).base + BitVec.ofNat 64 (8 * i)) 8 = true

theorem Current.count (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (valid : (l.buffers v).Valid v) :
    (s.reg 23).toNat = v.blobs.size := by
  have h := valid.ready.enough
  change 2097152 + 8192 * v.blobs.size ≤ v.capacity at h
  have := space.valid.capacity
  rw [d.tables.positions.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Cycle.guard (d : Cycle ctx l v entry i s)
    (space : Caller.Space l v (frame entry)) (valid : (l.buffers v).Valid v)
    (a : GuardAccess ctx s) : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s :=
  ⟨a.profile,d.pc,d.index,d.toCurrent.count space valid,a.code,a.entry,a.counter⟩

theorem Cycle.key (d : Cycle ctx l v entry i s) (g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s) (lt : i < v.blobs.size)
    (a : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) (tested s)) :
    Copy.Setup.Entry (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) ctx.profile ctx.base (tested s) := by
  have pos := g.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have counter : Loops.index .transcript s = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine ⟨a.profile,?_,a.code,a.entry,a.access,?_,?_,?_,a.read,a.write⟩
  · exact pos
  · rw [tested,Loops.branch]
    simpa (config := {decide := true}) [Copy.Setup.index,CPU.reg,CPU.put,Loops.index] using counter
  · rw [tested,Loops.branch]
    simpa (config := {decide := true}) [BlobRow.point,Copy.Setup.source,CPU.reg,CPU.put] using d.tables.positions.keys
  · rw [tested,Loops.branch]
    simpa (config := {decide := true}) [BlobRow.point,CPU.reg,CPU.put] using d.ptr

theorem Inside.proofCopy (d : Inside ctx l v entry i (Copy.Setup.offset true) s)
    (a : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s) :
    Copy.Setup.Entry (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) ctx.profile ctx.base s :=
  ⟨a.profile,d.pc,a.code,a.entry,a.access,d.index,d.tables.positions.proofs,d.ptr,a.read,a.write⟩

#print axioms Current.count
#print axioms Cycle.guard
#print axioms Cycle.key
#print axioms Inside.proofCopy
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
