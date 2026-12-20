import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordCycle

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


theorem savesCursor (y : Bool) (p : Placement) (base : BitVec 64) (s : State) (access : Granted y s) :
    (launch y p base s).readReg64 .x28 = s.readReg64 .x28 := by
  obtain ⟨align,read⟩ := access
  have aligned := beq_iff_eq.mp align
  cases y <;> simp (config := {decide := true}) [launch,Calls.entered,State.setPC,runDecoded,ops,Calculate.indexed,slot,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc,aligned] at read ⊢
  all_goals simp [read]

#print axioms savesCursor
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs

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

structure Inside (ctx : Context) (l : Caller.Layout) (v : Input) (entry : State) (i offset : Nat)
    (s : State) : Prop extends Current l v entry s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 offset
  index : s.readReg64 .x26 = BitVec.ofNat 64 i
  ptr : s.readReg64 .x28 = (Transcript.record (l.scratch v) v.blobs.size i).base

theorem Inside.serialize {j : Nat} (d : Inside ctx l v entry i j s)
    (leg : Leg ctx ((l.buffers v).layout v i).row y s time xs es t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Inside ctx l v entry i (if y then Copy.Setup.offset true else EncodeArgs.offset true) t := by
  have m := leg.movement space held rfl d.stack
  refine ⟨d.toCurrent.advance m space held,?_,?_,?_⟩
  · rw [leg.result.2.2.1,Serializer.link]
    cases y <;> rfl
  · exact leg.preserves.index.trans d.index
  · obtain ⟨_,c,_,walk⟩ := leg
    have front := EncodeArgs.savesCursor y ctx.profile ctx.base s c.start.read
    exact (congrFun walk.callRun.result.abi.nonvolatile 10).trans (front.trans d.ptr)

theorem afterTransfer (d : Current l v entry s)
    (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) s xs t)
    (index : s.readReg64 .x26 = BitVec.ofNat 64 i)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Inside ctx l v entry i (EncodeArgs.offset false) t := by
  have m := h.movement space held rfl
  refine ⟨d.advance m space held,h.result.2.2,?_,?_⟩
  · exact h.loop.1.trans index
  · exact h.loop.2.trans h.entry.cursor

#print axioms Inside.serialize
#print axioms afterTransfer
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
