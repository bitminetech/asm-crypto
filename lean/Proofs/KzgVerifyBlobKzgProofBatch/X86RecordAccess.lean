import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordInside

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

structure Installed (ctx : Context) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  code : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth

structure GuardAccess (ctx : Context) (s : Cpu) : Prop extends Installed ctx s where
  counter : Loops.Counter ctx.auth s
  target : canonical (s.rip + (x86Site .transcript).exitDelta) = true

structure CopyAccess (ctx : Context) (r : PointRow) (s : Cpu) : Prop extends Installed ctx s where
  forward : s.flags.df = false
  ready : Ready ctx.auth s (Copy.Setup.ops r.proof)
  fetch : ∀ q, DataByte ⟨false, ctx.base + BitVec.ofNat 64 (Copy.off r.proof), 2⟩ q → canonical q = true ∧ ctx.auth.executable q
  read : ∀ j < 48, canonical (r.source.base + BitVec.ofNat 64 j) = true ∧
    ctx.auth.readable (r.source.base + BitVec.ofNat 64 j)
  write : ∀ j < 48, canonical ((Transcript.dest r).base + BitVec.ofNat 64 j) = true ∧
    ctx.auth.writable ((Transcript.dest r).base + BitVec.ofNat 64 j)

theorem Current.count (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (valid : (l.buffers v).Valid v) :
    (s.regs.get .r13).toNat = v.blobs.size := by
  have h := valid.ready.enough
  change 2097152 + 8192 * v.blobs.size ≤ v.capacity at h
  have := space.valid.capacity
  rw [d.tables.positions.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Cycle.guard (d : Cycle ctx l v entry i s)
    (space : Caller.Space l v (frame entry)) (valid : (l.buffers v).Valid v)
    (a : GuardAccess ctx s) (live : s.ms = none) : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s :=
  ⟨a.profile,d.pc,d.index,d.toCurrent.count space valid,a.code,a.entry,a.counter,live,a.target⟩

theorem Cycle.key (d : Cycle ctx l v entry i s) (g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) (lt : i < v.blobs.size)
    (a : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) (tested s)) :
    Copy.Setup.Entry (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) ctx.adx ctx.profile ctx.base ctx.auth (tested s) := by
  have pos := g.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have counter : Loops.index s = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine ⟨a.profile,a.entry,a.code,?_,?_,a.forward,a.ready,?_,?_,?_,a.fetch,a.read,a.write⟩
  · exact pos
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]; exact g.live
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    exact counter
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    exact d.tables.positions.keys
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    exact d.ptr

theorem Inside.proofCopy (d : Inside ctx l v entry i (Copy.Setup.offset true) s)
    (a : CopyAccess ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s) (live : s.ms = none) :
    Copy.Setup.Entry (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) ctx.adx ctx.profile ctx.base ctx.auth s :=
  ⟨a.profile,a.entry,a.code,d.pc,live,a.forward,a.ready,d.index,d.tables.positions.proofs,d.ptr,a.fetch,a.read,a.write⟩

theorem Transfer.live (h : Transfer ctx r s xs t) : t.ms = none := by
  rw [h.done]
  exact (h.entry.run h.valid).2.2.2.2.2

theorem Leg.live (h : Leg ctx b y s time xs es t) : t.ms = none := by
  obtain ⟨_,_,_,walk⟩ := h
  exact walk.callRun.result.live

#print axioms Current.count
#print axioms Cycle.guard
#print axioms Cycle.key
#print axioms Inside.proofCopy
#print axioms Transfer.live
#print axioms Leg.live
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
