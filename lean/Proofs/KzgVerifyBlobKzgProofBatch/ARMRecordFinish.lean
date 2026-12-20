import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


theorem savesBuffer (y : Bool) (p : Placement) (base : BitVec 64) (s : State) (access : Granted y s) :
    (launch y p base s).readReg64 .x27 = s.readReg64 .x27 := by
  obtain ⟨align,read⟩ := access
  have aligned := beq_iff_eq.mp align
  cases y <;> simp (config := {decide := true}) [launch,Calls.entered,State.setPC,runDecoded,ops,Calculate.indexed,slot,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc,aligned] at read ⊢
  all_goals simp [read]

#print axioms savesBuffer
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
open Crypto.ARM64.Imported (BorrowEnvironment)

theorem Transfer.buffer (h : Transfer ctx r s xs t) :
    t.readReg64 .x27 = s.readReg64 .x27 := by
  rw [h.done]
  obtain ⟨_,start,_,_⟩ := h.entry.enter h.valid
  obtain ⟨_,_,_,_,same⟩ := Copy.copy48_effect _ _ start.rights
  have front (proof : Bool) :
      (Crypto.ARM64.Imported.runDecoded (Copy.Setup.ops proof) s).readReg64 .x27 = s.readReg64 .x27 := by
    cases proof <;> rfl
  exact (same .x27 (by decide) (by decide)).trans (front r.proof)

theorem Leg.buffer (h : Leg ctx b y s time xs es t) :
    t.readReg64 .x27 = s.readReg64 .x27 := by
  obtain ⟨_,c,_,walk⟩ := h
  have front := EncodeArgs.savesBuffer y ctx.profile ctx.base s c.start.read
  exact (congrFun walk.callRun.result.abi.nonvolatile 9).trans front

theorem Run.buffer (h : Run ctx (l.buffers v) v i time s trace f) :
    f.readReg64 .x27 = s.readReg64 .x27 := by
  induction h with
  | stop => rw [tested,Loops.branch];rfl
  | more turn _ ih =>
    obtain ⟨t,u,w,key,z,y,_,proof⟩ := turn.body.path
    rw [ih,Cursor.next,Loops.advance]
    exact proof.buffer.trans (y.buffer.trans (z.buffer.trans (key.buffer.trans
      (by rw [tested,Loops.branch];rfl))))

theorem initialBuffer (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (valid : (l.buffers v).Valid v) :
    (Header.out s).readReg64 .x27 = (Transcript.work (l.scratch v) v.blobs.size).base := by
  have first := (Header.metadata s h.access).1.trans h.ptr
  have second := (Header.domain_effect _ (h.literal valid.ready)).1
  exact Eq.trans (show (Header.out s).readReg64 .x27 = (Header.middle s).readReg64 .x27 by rfl)
    (second.trans first)

theorem Run.cursor (h : Run ctx (l.buffers v) v i time s trace f)
    (d : Cycle ctx l v entry i s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    f.readReg64 .x28 = (Transcript.digest (l.scratch v) v.blobs.size).base ∧ f.status = .Running := by
  induction h with
  | @stop i time s eq g =>
    subst i
    rw [tested,Loops.branch]
    exact ⟨d.ptr.trans (Transcript.cursor_done _ _),g.live⟩
  | more turn _ ih => exact ih (d.step turn space held)

structure Written (ctx : Context) (l : Caller.Layout) (v : Input) (entry s : State) : Prop
    extends Current l v entry s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (RandomArgs.offset false)
  cursor : s.readReg64 .x28 = (Transcript.digest (l.scratch v) v.blobs.size).base
  buffer : s.readReg64 .x27 = (Transcript.work (l.scratch v) v.blobs.size).base
  live : s.status = .Running

theorem written {a : Batch} (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v)
    (finished : Header.Complete ctx (l.buffers v) v a time s xs trace u) :
    Written ctx l v entry u := by
  have after := d.advance (headerFrame d h space held valid finished) space held
  have last := finished.records.run.cursor (d.begin h space held valid) space held
  refine ⟨after,finished.records.pc,last.1,?_,last.2⟩
  exact finished.records.run.buffer.trans (initialBuffer h valid)

#print axioms Transfer.buffer
#print axioms Leg.buffer
#print axioms Run.buffer
#print axioms initialBuffer
#print axioms Run.cursor
#print axioms written
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
