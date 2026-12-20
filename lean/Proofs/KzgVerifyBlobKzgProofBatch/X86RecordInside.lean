import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordCycle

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

theorem Current.localWord (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (same : t.regs.get .rsp = s.regs.get .rsp)
    (localMem : Crypto.BlsMillerLoop.Unchanged (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) (frame entry).localFrame)
    (j : Nat) (fit : j + 8 ≤ 152) :
    t.mem.readSize .q (t.regs.get .rsp + BitVec.ofNat 64 j) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 j) := by
  have valid := Crypto.HMACSHA256.stackRegion_valid (frame entry).sp (frame entry).own
    (by have := space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
  rw [same,d.stack,byteView_read64,byteView_read64]
  exact BlsPairingCheck.keep_word
    (localMem.sub (Crypto.HMACSHA256.regionSlice_inside _ j 8 valid fit))
    (Crypto.HMACSHA256.regionSlice_valid _ j 8 valid fit)

structure Inside (ctx : Context) (l : Caller.Layout) (v : Input) (entry : Cpu) (i offset : Nat)
    (s : Cpu) : Prop extends Current l v entry s where
  pc : s.rip = ctx.base + BitVec.ofNat 64 offset
  index : Loops.index s = BitVec.ofNat 64 i
  ptr : Cursor.cursor s = (Transcript.record (l.scratch v) v.blobs.size i).base

theorem Inside.serialize {j : Nat} (d : Inside ctx l v entry i j s)
    (leg : Leg ctx ((l.buffers v).layout v i).row y s time xs es t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Inside ctx l v entry i (if y then Copy.Setup.offset true else EncodeArgs.offset true) t := by
  have m := leg.movement space held rfl d.stack
  refine ⟨d.toCurrent.advance m space held,?_,?_,?_⟩
  · rw [leg.result.2.2.1,Serializer.link]
    cases y <;> rfl
  all_goals
    have e := leg.effect space held rfl (by change 232 ≤ 3688; decide)
      (by rw [d.stack]; rfl) rfl
    have word := d.toCurrent.localWord space m.stable (e.locals space held)
  · exact (word 80 (by decide)).trans d.index
  · exact (word 88 (by decide)).trans d.ptr

theorem afterTransfer (d : Current l v entry s)
    (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) s xs t)
    (index : Loops.index s = BitVec.ofNat 64 i)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Inside ctx l v entry i (EncodeArgs.offset false) t := by
  have m := h.movement space held rfl
  refine ⟨d.advance m space held,h.result.2.2,?_,?_⟩
  all_goals
    have word := d.localWord space m.stable ((h.effect space rfl).locals space)
  · exact (word 80 (by decide)).trans index
  · exact (word 88 (by decide)).trans h.entry.cursor

#print axioms Current.localWord
#print axioms Inside.serialize
#print axioms afterTransfer
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
