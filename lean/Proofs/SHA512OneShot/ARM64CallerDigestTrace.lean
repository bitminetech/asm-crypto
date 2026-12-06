import Proofs.SHA512OneShot.ARM64OptionalTrace
import Proofs.SHA512OneShot.ARM64CallerFinalReturn
import Proofs.SHA512Block.ARM64SeedDigestTrace
import Proofs.SHA512Block.ARM64SeedPadViewsTrace
import Proofs.SHA512Block.ARM64OneBlockTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay decodeAt)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks lastPadBlock firstPadBlock)
open Crypto.SHA512Block.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)

private def lastArgs := seedCallCode.take 3

private theorem lastArgsView (s : Arm64.State) :
    (runDecoded lastArgs s).pc = s.pc + 12#64 ∧ (runDecoded lastArgs s).status = s.status := ⟨by
      change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl, rfl⟩

set_option maxRecDepth 81152 in
private theorem lastCall_trace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 152#64) (pcT : t.pc = base + 152#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded seedCallCode s) ∧
      LinkedReplay t es (runDecoded seedCallCode t) ∧ es.length = 4 := by
  let u := runDecoded lastArgs s
  let v := runDecoded lastArgs t
  have va := lastArgsView s
  have vb := lastArgsView t
  have check : checkStraightLine seedFinalProgram 152 lastArgs = true := by decide +kernel
  obtain ⟨_, x⟩ := fragment_replay check pcS textS (va.2.trans liveS)
  obtain ⟨_, y⟩ := fragment_replay check pcT textT (vb.2.trans liveT)
  have agree : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have matched := replay_public x y agree (by intro impossible; contradiction) (by decide +kernel)
  have siteA : u.pc = base + 164#64 := by rw [show u.pc = _ from va.1, pcS, BitVec.add_assoc]; rfl
  have siteB : v.pc = base + 164#64 := by rw [show v.pc = _ from vb.1, pcT, BitVec.add_assoc]; rfl
  have decoded : decodeAt seedFinalProgram 164 = some (.bl 76#64) := by decide +kernel
  have forms := checkStraightLine_permitted check
  have p := finalBranchReplay decoded (by decide) siteA (x.keeps_code forms textS) (va.2.trans liveS)
  have q := finalBranchReplay decoded (by decide) siteB (y.keeps_code forms textT) (vb.2.trans liveT)
  have same := blEvents_same 76#64 (siteA.trans siteB.symm) matched.2.stack
  have linked := localLinkedForms forms
  have branch : [Arm64.Instr.bl 76#64].all linkedInstruction = true := by decide +kernel
  exact ⟨_, (LinkedReplay.from x linked).append (LinkedReplay.from p branch),
    (matched.1.symm ▸ LinkedReplay.from y linked).append ((congrArg (fun e => [e]) same).symm ▸ LinkedReplay.from q branch), by
    rw [List.length_append, x.event_count]; rfl⟩


set_option maxRecDepth 8192 in
private theorem lengthAndCall_trace {base : Word} {s t : Arm64.State} {a b : Word}
    (grantsA : LengthGrants s a) (grantsB : LengthGrants t b)
    (pcS : s.pc = base + 128#64) (pcT : t.pc = base + 128#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (hash : s.readReg64 .x19 = t.readReg64 .x19) (buf : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ es, LinkedReplay s es (enterLastBlock s) ∧ LinkedReplay t es (enterLastBlock t) ∧ es.length ≤ 16 := by
  let u := writeLength s
  let v := writeLength t
  have va := length_effect s a grantsA
  have vb := length_effect t b grantsB
  have activeA := va.status.trans liveS
  have activeB := vb.status.trans liveT
  have check : checkStraightLine seedFinalProgram 128 seedLengthCode = true := by decide +kernel
  obtain ⟨_, p⟩ := fragment_replay check pcS textS activeA
  obtain ⟨_, q⟩ := fragment_replay check pcT textT activeB
  have regs : PublicRegisters [19#5, 21#5] s t := by
    refine ⟨pcS.trans pcT.symm, sp, ?_⟩
    intro r hits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hits
    rcases hits with rfl | rfl
    · exact hash
    · exact buf
  have same := seedLength_tracePublic p q regs
  have readS : u.pc = base + 152#64 := by rw [show u.pc = _ from va.pc, pcS, BitVec.add_assoc]; rfl
  have readT : v.pc = base + 152#64 := by rw [show v.pc = _ from vb.pc, pcT, BitVec.add_assoc]; rfl
  have forms := checkStraightLine_permitted check
  obtain ⟨_, x, y, count⟩ := lastCall_trace readS readT (p.keeps_code forms textS) (q.keeps_code forms textT)
    activeA activeB (va.stack.trans (sp.trans vb.stack.symm))
  exact ⟨_, (LinkedReplay.from p (localLinkedForms forms)).append x,
    (same.symm ▸ LinkedReplay.from q (localLinkedForms forms)).append y, by
      rw [List.length_append, p.event_count, count]
      decide +kernel⟩

private theorem lastLinkedControl (s : Arm64.State) (count : Word) (grant : LengthGrants s count) :
    (enterLastBlock s).readReg64 .lr = s.pc + 40#64 := by
  have call := seedCall_effect (writeLength s)
  have length := length_effect s count grant
  change (runDecoded seedCallCode (writeLength s)).readReg64 .lr = _
  rw [call.link, show (writeLength s).pc = _ from length.pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem finalBlock_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp)
    (textA : (blockProgram (base + 624#64)).CodeLoaded a.lastEntry.mem)
    (textB : (blockProgram (base + 624#64)).CodeLoaded b.lastEntry.mem)
    (liveS : a.lastEntry.status = .Running) (liveT : b.lastEntry.status = .Running) :
    ∃ es, LinkedReplay a.lastEntry es (returnLastBlock a.preparedLength) ∧
      LinkedReplay b.lastEntry es (returnLastBlock b.preparedLength) ∧ es.length ≤ 16000 := by
  have sa := callerLastSite a
  have sb := callerLastSite b
  have a' := callerDigestInput a
  have b' := callerDigestInput b
  have same := sa.stack.trans ((congrArg (fun p : Word => p - 400#64) sp).trans sb.stack.symm)
  have src := sa.source.trans ((congrArg (fun p : Word => p - 304#64 + 72#64) sp).trans sb.source.symm)
  have hash := sa.hash.trans ((congrArg (fun p : Word => p - 304#64) sp).trans sb.hash.symm)
  have curA := (callerPreparedLength_site a).pc
  have curB := (callerPreparedLength_site b).pc
  have link : a.lastEntry.readReg64 .lr = b.lastEntry.readReg64 .lr :=
    (lastLinkedControl a.preparedLength _ (callerPreparedLength_site a).grants).trans
      ((congrArg (fun p : Word => p + 40#64) (curA.trans curB.symm)).trans (lastLinkedControl b.preparedLength _ (callerPreparedLength_site b).grants).symm)
  obtain ⟨_, x, y⟩ := oneBlock_tracePublic a'.compression b'.compression sa.pc sb.pc textA textB liveS liveT same src hash link
  have forms : (blockEntry ++ compressorTraceCode ++ blockReturn).all Crypto.Poly1305.ARM64.localInstruction = true := by
    decide +kernel
  exact ⟨_, LinkedReplay.from x (localLinkedForms forms), LinkedReplay.from y (localLinkedForms forms), by
    rw [x.event_count]
    decide +kernel⟩

private theorem digestInitView (s : Arm64.State) :
    (runDecoded digestInitialize s).pc = s.pc + 4#64 ∧ (runDecoded digestInitialize s).sp = s.sp ∧
    (runDecoded digestInitialize s).status = s.status ∧ (runDecoded digestInitialize s).readReg64 .x19 = s.readReg64 .x19 ∧
    (runDecoded digestInitialize s).readReg64 .x20 = s.readReg64 .x20 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem digestInitObserved {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents digestInitialize s = decodedEvents digestInitialize t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem finalBlockReturns {base : Word} (call : Invocation base) :
    (returnLastBlock call.preparedLength).pc = base + 552#64 := by
  have a := callerDigestInput call
  have result := runOneBlock_result call.lastEntry a.compression
  rw [show (returnLastBlock call.preparedLength).pc = _ from result.returns,
    show call.lastEntry.readReg64 .lr = _ from lastLinkedControl call.preparedLength _ (callerPreparedLength_site call).grants,
    (callerPreparedLength_site call).pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem digestWrite_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (dest : a.view.readReg64 .x1 = b.view.readReg64 .x1)
    (textS : (seedFinalProgram (base + 384#64)).CodeLoaded (returnLastBlock a.preparedLength).mem)
    (textT : (seedFinalProgram (base + 384#64)).CodeLoaded (returnLastBlock b.preparedLength).mem)
    (liveS : (returnLastBlock a.preparedLength).status = .Running)
    (liveT : (returnLastBlock b.preparedLength).status = .Running) :
    ∃ es, LinkedReplay (returnLastBlock a.preparedLength) es a.digestDone ∧
      LinkedReplay (returnLastBlock b.preparedLength) es b.digestDone ∧ es.length ≤ 64 := by
  let s := returnLastBlock a.preparedLength
  let t := returnLastBlock b.preparedLength
  let x := digestStart a.preparedLength
  let y := digestStart b.preparedLength
  have ia := callerDigestInput a
  have ib := callerDigestInput b
  have va := runOneBlock_result _ ia.compression
  have vb := runOneBlock_result _ ib.compression
  have aPos : s.pc = base + 384#64 + 168#64 := by rw [BitVec.add_assoc]; exact finalBlockReturns a
  have bPos : t.pc = base + 384#64 + 168#64 := by rw [BitVec.add_assoc]; exact finalBlockReturns b
  have st := va.stack.trans ((callerLastSite a).stack.trans
    ((congrArg (fun p : Word => p - 400#64) sp).trans ((callerLastSite b).stack.symm.trans vb.stack.symm)))
  have va' := digestInitView s
  have vb' := digestInitView t
  have check : checkStraightLine seedFinalProgram 168 digestInitialize = true := by decide +kernel
  obtain ⟨_, p⟩ := fragment_replay check aPos textS (va'.2.2.1.trans liveS)
  obtain ⟨_, q⟩ := fragment_replay check bPos textT (vb'.2.2.1.trans liveT)
  have stateStack : s.sp = t.sp := st
  have observations := digestInitObserved (aPos.trans bPos.symm) stateStack
  have agree := p.decoded_events.trans (observations.trans q.decoded_events.symm)
  have initSP := va'.2.1.trans (st.trans vb'.2.1.symm)
  have positionA : x.pc = base + 384#64 + 172#64 := by
    rw [show x.pc = _ from va'.1, aPos, BitVec.add_assoc]; rfl
  have positionB : y.pc = base + 384#64 + 172#64 := by
    rw [show y.pc = _ from vb'.1, bPos, BitVec.add_assoc]; rfl
  have paths (call : Invocation base) :
      (digestStart call.preparedLength).readReg64 .x19 = call.view.sp - 304#64 ∧
      (digestStart call.preparedLength).readReg64 .x20 = call.view.readReg64 .x1 := by
    let state := call.preparedLength
    have initial := callerPreparedLength_site call
    have final := callerDigestInput call
    have native := runOneBlock_result _ final.compression
    have len := length_effect state _ initial.grants
    have link19 : call.lastEntry.readReg64 .x19 = (writeLength state).readReg64 .x19 := rfl
    have link20 : call.lastEntry.readReg64 .x20 = (writeLength state).readReg64 .x20 := rfl
    have init := digestInitView (returnLastBlock state)
    exact ⟨init.2.2.2.1.trans ((native.kept.regs 19 (by decide)).trans (link19.trans (len.context.trans initial.context))),
      init.2.2.2.2.trans ((native.kept.regs 20 (by decide)).trans (link20.trans (len.output.trans initial.output)))⟩
  have left := paths a
  have right := paths b
  have src := left.1.trans ((congrArg (fun p : Word => p - 304#64) sp).trans right.1.symm)
  have dst := left.2.trans (dest.trans right.2.symm)
  have forms := checkStraightLine_permitted check
  obtain ⟨_, w, z⟩ := digestLoop_tracePublic ia.output ib.output positionA positionB
    (p.keeps_code forms textS) (q.keeps_code forms textT) (va'.2.2.1.trans liveS) (vb'.2.2.1.trans liveT)
    initSP src dst 8 (by decide)
  have stores := localLinkedForms (digestLoopCode_local 8)
  exact ⟨_, (LinkedReplay.from p (localLinkedForms forms)).append (LinkedReplay.from w stores),
    (agree.symm ▸ LinkedReplay.from q (localLinkedForms forms)).append (LinkedReplay.from z stores), by
      rw [List.length_append, p.event_count, w.event_count]
      decide +kernel⟩

set_option maxRecDepth 8192 in
theorem compressorProgram_loaded {base : Word} (call : Invocation base) :
    (blockProgram (base + 624#64)).CodeLoaded call.view.mem := by
  apply call.codeSlice (blockProgram (base + 624#64)) 624 rfl _ call.caller.image.blocks
  change 624 + (blockProgram 0#64).code.length ≤ 2256
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerDigest_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (input : a.view.readReg64 .x0 = b.view.readReg64 .x0)
    (output : a.view.readReg64 .x1 = b.view.readReg64 .x1)
    (offset : a.message.offset = b.message.offset) (size : a.message.bytes.size = b.message.bytes.size) :
    ∃ es, LinkedReplay a.view es a.digestDone ∧ LinkedReplay b.view es b.digestDone ∧
      es.length ≤ 16000 * (messageBlocks a.message.bytes.data).length + 35000 := by
  have ta := finalizeProgram_loaded a
  have tb := finalizeProgram_loaded b
  obtain ⟨_, setupA, setupB, setupBound⟩ := callerFinalizeFront_trace a b sp input offset size
  obtain ⟨_, paddingA, paddingB, paddingBound⟩ := callerPadding_trace a b sp size
    (setupA.keepsCode ta) (setupB.keepsCode tb)
  have throughPadA := setupA.append paddingA
  have throughPadB := setupB.append paddingB
  obtain ⟨_, extraA, extraB, extraBound⟩ := callerOptional_trace a b sp size
    (throughPadA.keepsCode ta) (throughPadB.keepsCode tb)
  have throughOptionalA := throughPadA.append extraA
  have throughOptionalB := throughPadB.append extraB
  have sa := callerPreparedLength_site a
  have sb := callerPreparedLength_site b
  have posA : a.preparedLength.pc = base + 384#64 + 128#64 := by rw [BitVec.add_assoc]; exact sa.pc
  have posB : b.preparedLength.pc = base + 384#64 + 128#64 := by rw [BitVec.add_assoc]; exact sb.pc
  have sameStack := sa.stack.trans ((congrArg (fun p : Word => p - 400#64) sp).trans sb.stack.symm)
  have sharedHash := sa.context.trans ((congrArg (fun p : Word => p - 304#64) sp).trans sb.context.symm)
  have sharedBuf := sa.buffer.trans ((congrArg (fun p : Word => p - 304#64 + 72#64) sp).trans sb.buffer.symm)
  obtain ⟨_, callA, callB, callBound⟩ := lengthAndCall_trace sa.grants sb.grants posA posB
    (throughOptionalA.keepsCode ta) (throughOptionalB.keepsCode tb)
    (linkedRunning throughOptionalA) (linkedRunning throughOptionalB) sameStack sharedHash sharedBuf
  have throughCallA := throughOptionalA.append callA
  have throughCallB := throughOptionalB.append callB
  obtain ⟨_, compressA, compressB, coreBound⟩ := finalBlock_trace a b sp
    (throughCallA.keepsCode (compressorProgram_loaded a)) (throughCallB.keepsCode (compressorProgram_loaded b))
    (linkedRunning throughCallA) (linkedRunning throughCallB)
  have throughCompressA := throughCallA.append compressA
  have throughCompressB := throughCallB.append compressB
  obtain ⟨_, digestA, digestB, digestBound⟩ := digestWrite_trace a b sp output
    (throughCompressA.keepsCode ta) (throughCompressB.keepsCode tb)
    (linkedRunning throughCompressA) (linkedRunning throughCompressB)
  exact ⟨_, throughCompressA.append digestA, throughCompressB.append digestB, by simp only [List.length_append]; omega⟩

private theorem digestFinalCursor {base : Word} (a : Invocation base) :
    a.digestDone.pc = base + 384#64 + BitVec.ofNat 64 (SeedRoutine.finalize.restoreOffset - 4) := by
  have site := callerPreparedLength_site a
  have ready := callerDigestInput a
  have value := finalDigest_result a.preparedLength _ (lastPadBlock a.message.bytes.data) ready
  rw [show a.digestDone.pc = _ from value.cursor, site.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem callerFinalized_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (input : a.view.readReg64 .x0 = b.view.readReg64 .x0)
    (output : a.view.readReg64 .x1 = b.view.readReg64 .x1)
    (offset : a.message.offset = b.message.offset) (size : a.message.bytes.size = b.message.bytes.size) :
    ∃ es, LinkedReplay a.view es a.finalized ∧ LinkedReplay b.view es b.finalized ∧
      es.length ≤ 16000 * (messageBlocks a.message.bytes.data).length + 35100 := by
  obtain ⟨_, p, q, bound⟩ := callerDigest_trace a b sp input output offset size
  have sa := callerFinalizeSite a
  have sb := callerFinalizeSite b
  have entrySP := sa.entryStack.trans ((congrArg (fun p : Word => p - 304#64) sp).trans sb.entryStack.symm)
  obtain ⟨_, x, y, tailBound⟩ := statusRestore_trace .finalize (callerFinalReturnFrame a) (callerFinalReturnFrame b)
    (digestFinalCursor a) (digestFinalCursor b) (p.keepsCode (finalizeProgram_loaded a)) (q.keepsCode (finalizeProgram_loaded b))
    (linkedRunning p) (linkedRunning q) entrySP (sa.entryLink.trans sb.entryLink.symm)
  exact ⟨_, p.append x, q.append y, by rw [List.length_append]; omega⟩

end Crypto.SHA512OneShot.ARM64
