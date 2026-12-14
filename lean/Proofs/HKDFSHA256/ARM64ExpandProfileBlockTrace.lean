import Proofs.HKDFSHA256.ARM64ExpandProfileBlock
import Proofs.HKDFSHA256.ARM64ExpandInnerTrace

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr rangeEvents range_agree_on routineAddress FinishPublic)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ProfileBlockObservations.same_trace {fast os base a b s t headA headB prkA prkB infoA infoB n m i xs ys}
    (left : ProfileBlockObservations fast os base a s headA prkA infoA n i xs)
    (right : ProfileBlockObservations fast os base b t headB prkB infoB m i ys)
    (same : ExpandPublic a b prkA infoA prkB infoB n m)
    (stack : localStack s = localStack t) :
    xs = ys := by
  let invA := left.digest.beforeBlock
  let invB := right.digest.beforeBlock
  have len : headA.cpu.readReg64 .x23 = headB.cpu.readReg64 .x23 :=
    invA.parameters.length.trans ((congrArg (BitVec.ofNat 64) same.length).trans invB.parameters.length.symm)
  have produced : headA.cpu.readReg64 .x26 = headB.cpu.readReg64 .x26 := invA.produced.trans invB.produced.symm
  have scratch : headA.cpu.readReg64 .x21 = headB.cpu.readReg64 .x21 :=
    invA.parameters.scratch.trans (same.scratchAddress.trans invB.parameters.scratch.symm)
  have count : headA.cpu.readReg64 .x25 = headB.cpu.readReg64 .x25 :=
    invA.infoLength.trans ((congrArg (BitVec.ofNat 64) same.infoCount).trans invB.infoLength.symm)
  have counter : headA.cpu.readReg64 .x24 = headB.cpu.readReg64 .x24 := invA.counter.trans invB.counter.symm
  have initialPC : headA.cpu.pc = headB.cpu.pc := invA.pc.trans invB.pc.symm
  have initialSP : headA.cpu.sp = headB.cpu.sp := invA.sp.trans (stack.trans invB.sp.symm)
  have guard : (loopGuard headA.cpu).pc = (loopGuard headB.cpu).pc := by
    change headA.cpu.pc + (if (headA.cpu.readReg64 .x23).toNat ≤ (headA.cpu.readReg64 .x26).toNat then 248#64 else 8#64) =
      headB.cpu.pc + (if (headB.cpu.readReg64 .x23).toNat ≤ (headB.cpu.readReg64 .x26).toNat then 248#64 else 8#64)
    rw [initialPC, len, produced]
  have inner := left.messageTrace.same_trace right.messageTrace initialPC initialSP guard scratch count counter
    invA.live invB.live left.messageLive right.messageLive
  have msgSP : left.message.sp = right.message.sp := left.messageSP.trans (stack.trans right.messageSP.symm)
  have msgPC : left.message.pc = right.message.pc := left.messagePC.trans right.messagePC.symm
  have messageAddr : left.message.readReg64 .x21 = right.message.readReg64 .x21 :=
    (left.messageRegs ⟨2, by decide⟩).trans (scratch.trans (right.messageRegs ⟨2, by decide⟩).symm)
  have finishArgs := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_finish_arguments base left.message left.messagePC)
    (expand_finish_arguments base right.message right.messagePC)
    left.messageLive right.messageLive msgPC msgSP (by simp [RegistersAgree])).1
  have hmac := left.hmac.same_complete_trace (s := ⟨finishArguments base left.message, headA.fpcr⟩)
    (t := ⟨finishArguments base right.message, headB.fpcr⟩) right.hmac
    (show FinishPublic (finishArguments base left.message) (finishArguments base right.message)
      (hkdfBlockInner prkA infoA i a.scratch.bytes) (hkdfBlockInner prkB infoB i b.scratch.bytes) from
      ⟨rfl, msgSP, congrArg (· + 8#64) messageAddr, congrArg (· + 96#64) msgSP,
        congrArg (· + 160#64) msgSP, rfl, rfl, by simp only [hkdfBlockInner_size, same.infoCount]⟩)
  have digestLen : left.digestState.cpu.readReg64 .x23 = right.digestState.cpu.readReg64 .x23 :=
    (left.digest.regs ⟨4, by decide⟩).trans (len.trans (right.digest.regs ⟨4, by decide⟩).symm)
  have digestDone : left.digestState.cpu.readReg64 .x26 = right.digestState.cpu.readReg64 .x26 :=
    (left.digest.regs ⟨7, by decide⟩).trans (produced.trans (right.digest.regs ⟨7, by decide⟩).symm)
  have destination : headA.cpu.readReg64 .x27 = headB.cpu.readReg64 .x27 :=
    invA.outputPtr.trans ((congrArg (· + 24#64) same.outputAddress).trans invB.outputPtr.symm)
  have digestDest : left.digestState.cpu.readReg64 .x27 = right.digestState.cpu.readReg64 .x27 :=
    (left.digest.regs ⟨8, by decide⟩).trans (destination.trans (right.digest.regs ⟨8, by decide⟩).symm)
  have copyArgs := expand_output_arguments_trace (left.digest.pc.trans right.digest.pc.symm)
    (left.digest.sp.trans (stack.trans right.digest.sp.symm)) digestLen digestDone digestDest
  have step := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_step_counter left.copy.copied) (expand_step_counter right.copy.copied)
    left.copy.copiedLive right.copy.copiedLive
    (left.copy.copiedPC.trans right.copy.copiedPC.symm)
    (left.copy.copiedSP.trans (stack.trans right.copy.copiedSP.symm))
    (by simp [RegistersAgree])).1
  have emitted : left.outputEvents = right.outputEvents := by
    have length : min (n - 32 * i) 32 = min (m - 32 * i) 32 :=
      congrArg (fun k => min (k - 32 * i) 32) same.length
    rw [left.copy.shape, right.copy.shape, copyArgs, stack, same.outputAddress, length, step]
  rw [left.shape, right.shape, inner, finishArgs, hmac, emitted]

end Crypto.HKDFSHA256.ARM64
