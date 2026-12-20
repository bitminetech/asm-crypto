import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordSites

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

structure ExitAccess (ctx : Context) (s : Cpu) : Prop extends Installed ctx s where
  ready : Ready ctx.auth s [Cursor.inc]
  jump : Installed ctx (Cursor.updated s)
  counter : Loops.Counter ctx.auth (Cursor.updated s)
  target : canonical ((Cursor.updated s).rip + (x86Site .transcript).backDelta) = true

theorem Current.slot (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (j : Nat) (fits : j + 8 ≤ 104) :
    (⟨s.regs.get .rsp + BitVec.ofNat 64 j,8⟩ : Region).Valid ∧
    (⟨s.regs.get .rsp + BitVec.ofNat 64 j,8⟩ : Region).Disjoint (l.scratch v) := by
  have b := Initialize.split space.room
  rw [d.stack]
  have sub := Crypto.HMACSHA256.regionSlice_inside _ j 8 b.localValid fits
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ j 8 b.localValid fits,
    fun q hit => space.scratch q ⟨b.localIn q (sub q hit.1),hit.2⟩⟩

theorem Transfer.exit (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s xs t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (a : ExitAccess ctx t) : Cursor.Exit ctx.profile ctx.base (l.scratch v) v.blobs.size i ctx.adx ctx.auth t := by
  have m := h.movement space held rfl
  have endState := d.advance m space held
  have count := endState.count space valid
  have small : i < 2^64 := lt.trans (count ▸ (t.regs.get .r13).isLt)
  have pos := h.result.2.2
  have word := d.localWord space m.stable ((h.effect space rfl).locals space)
  have index : Loops.index t = BitVec.ofNat 64 i := (word 80 (by decide)).trans h.entry.idx
  have ptr : Cursor.cursor t = (Transcript.record (l.scratch v) v.blobs.size i).base := (word 88 (by decide)).trans h.entry.cursor
  have here := endState.slot space 88 (by decide)
  have idx := endState.slot space 80 (by decide)
  have stack : Loops.addr (Cursor.updated t) = t.regs.get .rsp + 80#64 := by
    rw [Cursor.effect t h.live]; rfl
  refine ⟨a.profile,pos,a.code,a.entry,h.live,a.ready,here.1,here.2,?_,?_,ptr,
    a.jump.profile,?_,?_,?_,a.jump.code,a.jump.entry,a.counter,?_,a.target⟩
  · rw [stack];exact idx.1
  · rw [stack];exact idx.2
  · have pc : (Cursor.updated t).rip = t.rip + 9#64 := by rw [Cursor.effect _ h.live]
    rw [pc,pos,BitVec.add_assoc]; rfl
  · have same : Loops.index (Cursor.updated t) = Loops.index t := by
      rw [Cursor.effect _ h.live]
      simp only [Loops.index,Loops.addr,Cursor.atStack,byteView_read64,byteView_write64]
      apply StackSlots.other
      intro j
      have := j.isLt
      change 8 ≤ (80#64 + BitVec.ofNat 64 j.val - 88#64).toNat
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    rw [same,index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · rw [Cursor.effect _ h.live]; exact count
  · rw [Cursor.effect _ h.live]; exact h.live

#print axioms Current.slot
#print axioms Transfer.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
