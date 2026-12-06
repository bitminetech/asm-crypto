import Proofs.SHA512OneShot.X86CallerDigest

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.SHA512Block.X86_64 (finalLengthDone finalLengthReady finalLengthStore_effect finalEmitCode finalEmit_effect
  digestAddress hashAddress)
open Crypto.X86_64 (byteView_read)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Poly1305.X86_64 (callerStack)

structure DigestFrameAt (s t : Cpu) (p : Val) : Prop where
  byte : t.mem.read p = s.mem.read p

private theorem composeFrame (start pad prep encoded entered compressed done : Cpu) (p : Val)
    (afterPad : pad.mem.read p = start.mem.read p) (afterPrep : prep.mem.read p = pad.mem.read p)
    (afterLength : encoded.mem.read p = prep.mem.read p) (afterCall : entered.mem.read p = encoded.mem.read p)
    (afterCompress : compressed.mem.read p = entered.mem.read p) (afterEmit : done.mem.read p = compressed.mem.read p) :
    DigestFrameAt start done p :=
  ⟨afterEmit.trans (afterCompress.trans (afterCall.trans (afterLength.trans (afterPrep.trans afterPad))))⟩

set_option maxRecDepth 8192 in
theorem callerDigest_frame {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (work : 704 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat)
    (context : 64 ≤ (p - (s.regs.get .rsp - 264#64)).toNat)
    (buffer : 128 ≤ (p - (s.regs.get .rsp - 264#64 + 72#64)).toNat)
    (digest : 64 ≤ (p - s.regs.get .rsi).toNat) :
    DigestFrameAt (callerFinalizeSaved s m) (callerDigestDone s m) p := by
  let opened := callerFinalizeSaved s m
  let pad := callerPadded s m
  let ready := callerPreparedLength s m
  let encoded := finalLengthDone ready
  let inner := lastEntry ready
  let compressed := lastReturned ready
  let out := callerDigestDone s m
  let count := BitVec.ofNat 64 m.bytes.size
  let block := lastPadBlock m.bytes.data
  let bufferAddr := s.regs.get .rsp - 264#64 + 72#64
  have opening := callerFinalizeSite call
  have padRegs := callerPadRegisters call
  have padFrame : pad.mem.read p = opened.mem.read p :=
    (callerPaddedResult call).outside p (by rw [opening.context]; exact buffer)
  have buf : pad.regs.get .r12 = bufferAddr := padRegs.buffer.trans (congrArg (· + 72#64) opening.context)
  have padSP : pad.regs.get .rsp - 704#64 = s.regs.get .rsp - 1032#64 := by
    rw [show pad.regs.get .rsp = _ from padRegs.stack, opening.stack, BitVec.sub_sub]
    rfl
  have layout := callerPreparedLength_site call
  have prepFrame : ready.mem.read p = pad.mem.read p :=
    layout.memory.outside p (fun _ => by rw [padSP]; exact work)
      (by rw [show pad.regs.get .rbx = _ from padRegs.context, opening.context]; exact context)
      (by rw [buf]; exact (by decide : 112 ≤ 128).trans buffer)
  have write := lengthRead_effect ready layout.live count layout.count
  have did := finalLengthStore_effect (finalLengthReady ready) write.live
  have stores := length_memory ready layout.live count layout.count
  have encodedFrame : encoded.mem.read p = ready.mem.read p := by
    rw [show encoded.mem = _ from stores, layout.buffer, store64_outside, store64_outside]
    · exact frameOffset p bufferAddr 112 128 8 (by decide) (by decide) buffer
    · exact frameOffset p bufferAddr 120 128 8 (by decide) (by decide) buffer
  have input := callerFinalDigestInput call
  have writtenPC : encoded.rip = ready.rip + 31#64 := by
    rw [show encoded.rip = _ from did.pc, write.pc, BitVec.add_assoc]; rfl
  have called := finalCall_effect encoded 116#64 did.live (by
    rw [writtenPC, BitVec.add_assoc, BitVec.add_assoc]
    exact input.linked)
  have stays (r : GPR) (a : r ≠ .rax) (d : r ≠ .rdx) : encoded.regs.get r = ready.regs.get r :=
    length_keepsReg ready layout.live count layout.count r a d
  have pushed : inner.regs.get .rsp = s.regs.get .rsp - 336#64 := by
    rw [show inner.regs.get .rsp = _ from called.stack, stays _ (by decide) (by decide), layout.stack, BitVec.sub_sub]
    rfl
  have pushAt : s.regs.get .rsp - 336#64 = s.regs.get .rsp - 1032#64 + 696#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have callFrame : inner.mem.read p = encoded.mem.read p := by
    rw [show inner.mem = _ from called.memory, stays _ (by decide) (by decide), layout.stack, BitVec.sub_sub,
      show 328#64 + 8#64 = 336#64 from rfl, pushAt]
    exact store64_outside _ _ _ _ (frameOffset p _ 696 704 8 (by decide) (by decide) work)
  have regs := runCompressor_result inner [block] input.compressed
  have coreStack : callerStack inner 648#64 = s.regs.get .rsp - 1032#64 := by
    rw [callerStack, pushed, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have innerContext : hashAddress inner = s.regs.get .rsp - 264#64 :=
    called.hash.trans ((stays _ (by decide) (by decide)).trans layout.context)
  have compressFrame : compressed.mem.read p = inner.mem.read p :=
    regs.outside p (by rw [coreStack]; exact (by decide : 696 ≤ 704).trans work)
      (by rw [innerContext]; exact context)
  have dest : compressed.regs.get .rbp = s.regs.get .rsi :=
    (regs.saved 1).trans (called.result.trans ((stays _ (by decide) (by decide)).trans layout.output))
  have h : compressed.regs.get .rbx = ready.regs.get .rbx :=
    (regs.saved 0).trans (called.context.trans (stays _ (by decide) (by decide)))
  have gap (i j : Fin 8) :
      64 ≤ (digestAddress compressed i.val + BitVec.ofNat 64 j.val - compressed.regs.get .rbp).toNat := by
    unfold digestAddress
    rw [h, dest, ← layout.output]
    exact input.separate i j
  have emitted := finalEmit_effect compressed regs.live gap
  have outputFrame : out.mem.read p = compressed.mem.read p := by
    rw [← byteView_read, ← byteView_read compressed.mem, show Crypto.X86_64.byteView out.mem = _ from emitted.memory]
    apply read8_of_cell
    exact writeWords_outside _ _ _ 8 _ (by rw [dest]; exact digest)
  exact composeFrame _ _ _ _ _ _ _ p padFrame prepFrame encodedFrame callFrame compressFrame outputFrame

end Crypto.SHA512OneShot.X86_64
