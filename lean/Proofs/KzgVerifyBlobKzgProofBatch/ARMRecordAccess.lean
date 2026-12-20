import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordInside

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

structure Installed (ctx : Context) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  code : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem

structure GuardAccess (ctx : Context) (s : State) : Prop extends Installed ctx s

structure CopyAccess (ctx : Context) (r : PointRow) (s : State) : Prop extends Installed ctx s where
  read : ∀ i : Fin 6, s.mem.canRead (r.source.base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 6, s.mem.canWrite ((Transcript.dest r).base + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem Current.count (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (valid : (l.buffers v).Valid v) :
    (s.readReg64 .x25).toNat = v.blobs.size := by
  have h := valid.ready.enough
  change 2097152 + 8192 * v.blobs.size ≤ v.capacity at h
  have := space.valid.capacity
  rw [d.tables.positions.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Cycle.guard (d : Cycle ctx l v entry i s)
    (space : Caller.Space l v (frame entry)) (valid : (l.buffers v).Valid v)
    (a : GuardAccess ctx s) (live : s.status = .Running) : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s :=
  ⟨a.profile,d.pc,d.index,d.toCurrent.count space valid,a.code,live⟩

theorem Cycle.key (d : Cycle ctx l v entry i s) (g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s) (lt : i < v.blobs.size)
    (a : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) (tested s)) :
    Copy.Setup.Entry (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) ctx.profile ctx.base (tested s) := by
  have pos := g.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have counter : s.readReg64 .x26 = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine ⟨a.profile,?_,a.code,?_,?_,?_,?_,a.read,a.write⟩
  · exact pos
  · rw [tested,Loops.branch]; exact g.live
  · rw [tested,Loops.branch]
    exact counter
  · rw [tested,Loops.branch]
    exact d.tables.positions.keys
  · rw [tested,Loops.branch]
    exact d.ptr

theorem Inside.proofCopy (d : Inside ctx l v entry i (Copy.Setup.offset true) s)
    (a : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s) (live : s.status = .Running) :
    Copy.Setup.Entry (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) ctx.profile ctx.base s :=
  ⟨a.profile,d.pc,a.code,live,d.index,d.tables.positions.proofs,d.ptr,a.read,a.write⟩

theorem Transfer.live (h : Transfer ctx r s xs t) : t.status = .Running := by
  rw [h.done]
  exact (h.entry.run h.valid).2.2.2.2

theorem Leg.live (h : Leg ctx b y s time xs es t) : t.status = .Running := by
  obtain ⟨_,_,_,walk⟩ := h
  exact walk.callRun.result.running

#print axioms Current.count
#print axioms Cycle.guard
#print axioms Cycle.key
#print axioms Inside.proofCopy
#print axioms Transfer.live
#print axioms Leg.live
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
