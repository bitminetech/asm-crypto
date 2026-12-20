import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordCycle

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

theorem Current.localWord (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (same : t.reg 2 = s.reg 2)
    (localMem : Crypto.BlsMillerLoop.Unchanged s.mem t.mem (frame entry).localFrame)
    (j : Nat) (fit : j + 8 ≤ 160) :
    t.mem.read64 (t.reg 2 + BitVec.ofNat 64 j) =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 j) := by
  have valid := Crypto.HMACSHA256.stackRegion_valid (frame entry).sp (frame entry).own
    (by have := space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
  rw [same,d.stack]
  exact BlsPairingCheck.keep_word
    (localMem.sub (Crypto.HMACSHA256.regionSlice_inside _ j 8 valid fit))
    (Crypto.HMACSHA256.regionSlice_valid _ j 8 valid fit)

structure Inside (ctx : Context) (l : Caller.Layout) (v : Input) (entry : CPU) (i offset : Nat)
    (s : CPU) : Prop extends Current l v entry s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 offset
  index : Loops.index .transcript s = BitVec.ofNat 64 i
  ptr : s.reg 24 = (Transcript.record (l.scratch v) v.blobs.size i).base + 48#64

theorem Inside.serialize {j : Nat} (d : Inside ctx l v entry i j s)
    (leg : Leg ctx ((l.buffers v).layout v i).row y s time xs es t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Inside ctx l v entry i (if y then Copy.Setup.offset true else EncodeArgs.offset true) t := by
  have m := leg.movement space held rfl d.stack
  refine ⟨d.toCurrent.advance m space held,?_,?_,?_⟩
  · rw [leg.result.2.2.1,Serializer.link]
    cases y <;> rfl
  all_goals
    have e := leg.effect space held rfl (by change 368 ≤ 3904; decide)
      (by rw [d.stack]; simp [Crypto.BlsMillerLoop.Stack.child,frame])
    have word := d.toCurrent.localWord space m.stable (e.locals space held)
  · exact (word 40 (by decide)).trans d.index
  · exact leg.preserves.index.trans d.ptr

theorem afterTransfer (d : Current l v entry s)
    (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) s xs t)
    (index : Loops.index .transcript s = BitVec.ofNat 64 i)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Inside ctx l v entry i (EncodeArgs.offset false) t := by
  have m := h.movement space held rfl
  refine ⟨d.advance m space held,h.result.2.2,?_,?_⟩
  all_goals
    have word := d.localWord space m.stable ((h.effect space rfl).locals space)
  · exact (word 40 (by decide)).trans index
  · change t.reg 24#5 = _
    rw [h.done,(h.entry.run h.valid).2.2.2,← Transcript.dest_base]
    simp [BlobRow.point]
    rfl

#print axioms Current.localWord
#print axioms Inside.serialize
#print axioms afterTransfer
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
