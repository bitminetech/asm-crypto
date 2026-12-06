import Proofs.SHA512OneShot.ARM64CallerBlockFrontTrace
import Proofs.SHA512OneShot.ARM64CallerUpdateReturn
import Proofs.SHA512OneShot.ARM64TailCopyTrace
import Proofs.SHA512Block.ARM64SeedUpdateViewsTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.Reference.SHA512Block (Block Word)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.SHA512Block.ARM64 (SeedRoutine SeedFrameReturn seedFrames_decodes seedFrame_restorePublic seedFrame_leave
  seedStatusZero seedCopyTest wrapperUpdateEntry wrapperCallee wrapperUpdateSite WrapperCall updateSetup_decodes
  updateTailArgsCode updateTail_tracePublic)

theorem linkedRunning {s t : Arm64.State} {events} (path : LinkedReplay s events t) :
    t.status = .Running := by
  induction path with
  | nil _ run => exact run
  | step _ _ _ _ _ done => exact done

private theorem statusObserved {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents seedStatusZero s = decodedEvents seedStatusZero t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem seedFragmentReplay (routine : SeedRoutine) {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr}
    (check : checkStraightLine routine.image off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (text : (routine.image base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    ∃ es, Crypto.Poly1305.ARM64.Replay (routine.image base) s code es (runDecoded code s) := by
  cases routine <;> exact fragment_replay check pc text live

set_option maxRecDepth 8192 in
theorem statusRestore_trace (routine : SeedRoutine) {base : Word} {entryA entryB s t : Arm64.State}
    (frameA : SeedFrameReturn routine entryA s) (frameB : SeedFrameReturn routine entryB t)
    (pcS : s.pc = base + BitVec.ofNat 64 (routine.restoreOffset - 4))
    (pcT : t.pc = base + BitVec.ofNat 64 (routine.restoreOffset - 4))
    (textS : (routine.image base).CodeLoaded s.mem) (textT : (routine.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : entryA.sp = entryB.sp) (link : entryA.readReg64 .lr = entryB.readReg64 .lr) :
    ∃ es, LinkedReplay s es (runDecoded routine.restore (zeroStatus s)) ∧
      LinkedReplay t es (runDecoded routine.restore (zeroStatus t)) ∧ es.length ≤ 32 := by
  have check : checkStraightLine routine.image (routine.restoreOffset - 4) seedStatusZero = true := by
    cases routine <;> decide +kernel
  have saveA := SeedFrameReturn.zeroStatus frameA
  have saveB := SeedFrameReturn.zeroStatus frameB
  have aliveA := (zeroStatus_running s).trans liveS
  have aliveB := (zeroStatus_running t).trans liveT
  obtain ⟨_, a⟩ := seedFragmentReplay routine check pcS textS aliveA
  obtain ⟨_, b⟩ := seedFragmentReplay routine check pcT textT aliveB
  have sameSP := frameA.stack.trans ((congrArg (fun p : Word => p - 96#64 - routine.locals) sp).trans frameB.stack.symm)
  have same := a.decoded_events.trans ((statusObserved (pcS.trans pcT.symm) sameSP).trans b.decoded_events.symm)
  have mark := checkStraightLine_permitted check
  have site (state : Arm64.State) (pc : state.pc = base + BitVec.ofNat 64 (routine.restoreOffset - 4)) :
      (zeroStatus state).pc = base + BitVec.ofNat 64 routine.restoreOffset := by
    rw [zeroStatus_cursor, pc, BitVec.add_assoc]
    cases routine <;> rfl
  have effectA := seedFrame_leave routine _ _ saveA
  have effectB := seedFrame_leave routine _ _ saveB
  obtain ⟨_, tailA⟩ := seedFragmentReplay routine (seedFrames_decodes routine).2 (site s pcS)
    (a.keeps_code mark textS) (effectA.status.trans (frameA.status.symm.trans liveS))
  obtain ⟨_, tailB⟩ := seedFragmentReplay routine (seedFrames_decodes routine).2 (site t pcT)
    (b.keeps_code mark textT) (effectB.status.trans (frameB.status.symm.trans liveT))
  have obs := seedFrame_restorePublic routine saveA saveB ((site s pcS).trans (site t pcT).symm) sp link
  have matched := tailA.decoded_events.trans (obs.trans tailB.decoded_events.symm)
  have forms := localLinkedForms (checkStraightLine_permitted (seedFrames_decodes routine).2)
  refine ⟨_, (LinkedReplay.from a (localLinkedForms mark)).append (LinkedReplay.from tailA forms),
    (same.symm ▸ LinkedReplay.from b (localLinkedForms mark)).append (matched.symm ▸ LinkedReplay.from tailB forms), ?_⟩
  simp only [List.length_append, a.event_count, tailA.event_count]
  cases routine <;> decide +kernel

private theorem copyCodeLength (n : Nat) : (seedCopyCode n).length = n * 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have fixed : (seedCopyTest ++ Crypto.SHA512Block.ARM64.seedCopyByte).length = 5 := rfl
    rw [seedCopyCode, List.length_append, ih, fixed]
    omega

private theorem commonLength {m n : Crypto.Reference.ByteList} (size : m.bytes.size = n.bytes.size) :
    (messageBlocks m.bytes.data).length = (messageBlocks n.bytes.data).length := by
  rw [messageBlocks_length, messageBlocks_length]
  exact congrArg (fun n : Nat => n / 128) size

set_option maxRecDepth 8192 in
theorem callerTail_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (input : a.view.readReg64 .x0 = b.view.readReg64 .x0)
    (offset : a.message.offset = b.message.offset) (size : a.message.bytes.size = b.message.bytes.size)
    (textA : (SeedRoutine.update.image (base + 160#64)).CodeLoaded a.blockFront.mem)
    (textB : (SeedRoutine.update.image (base + 160#64)).CodeLoaded b.blockFront.mem) :
    ∃ es, LinkedReplay a.blockFront es (callerUpdateBody a.view a.message) ∧
      LinkedReplay b.blockFront es (callerUpdateBody b.view b.message) ∧
      es.length ≤ 16000 * (messageBlocks a.message.bytes.data).length + 700 := by
  let left := messageBlocks a.message.bytes.data
  let right := messageBlocks b.message.bytes.data
  let s := a.blockFront
  let t := b.blockFront
  let u := updateAfterBlocks left s
  let v := updateAfterBlocks right t
  let x := updateTailEntry left s
  let y := updateTailEntry right t
  have pa := callerBlockSite a
  have pb := callerBlockSite b
  have readyA := callerUpdateData a
  have readyB := callerUpdateData b
  have va := updateTailEntry_result s left readyA.compressed
  have vb := updateTailEntry_result t right readyB.compressed
  have pointer := pa.context.trans ((congrArg (fun p : Word => p - 304#64) sp).trans pb.context.symm)
  have blockSP := pa.stack.trans ((congrArg (fun p : Word => p - 400#64) sp).trans pb.stack.symm)
  have source : s.readReg64 .x20 = t.readReg64 .x20 := by
    rw [show s.readReg64 .x20 = _ from pa.source, show t.readReg64 .x20 = _ from pb.source, input, offset]
  have sizeWord : s.readReg64 .x21 = t.readReg64 .x21 :=
    pa.length.trans ((congrArg (BitVec.ofNat 64) size).trans pb.length.symm)
  have xt : x.sp = y.sp := va.stack.trans (blockSP.trans vb.stack.symm)
  have xs : x.readReg64 .x20 = y.readReg64 .x20 :=
    va.source.trans ((congrArg₂ (fun (p : Word) (n : Nat) => p + (BitVec.ofNat 64 n <<< 7)) source
      (commonLength size)).trans vb.source.symm)
  have xd : x.readReg64 .x11 = y.readReg64 .x11 :=
    va.target.trans ((congrArg (fun p : Word => p + 72#64) pointer).trans vb.target.symm)
  have copyPC_A : x.pc = base + 160#64 + 172#64 := by
    rw [show x.pc = _ from va.cursor, show s.pc = _ from pa.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have copyPC_B : y.pc = base + 160#64 + 172#64 := by
    rw [show y.pc = _ from vb.cursor, show t.pc = _ from pb.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fa := tailArguments_effect u
  have fb := tailArguments_effect v
  have site (p q : Word) (h : p + 8#64 = q + 172#64) : p = q + BitVec.ofNat 64 164 := by
    rw [← BitVec.add_sub_cancel p 8#64, h, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have argsPC_A : u.pc = base + 160#64 + BitVec.ofNat 64 164 := site _ _ (fa.cursor.symm.trans copyPC_A)
  have argsPC_B : v.pc = base + 160#64 + BitVec.ofNat 64 164 := site _ _ (fb.cursor.symm.trans copyPC_B)
  obtain ⟨_, p, q, blocksBound⟩ := callerBlocks_trace a b sp input offset size textA textB
  have activeA := fa.status.trans (linkedRunning p)
  have activeB := fb.status.trans (linkedRunning q)
  obtain ⟨_, argA⟩ := fragment_replay updateSetup_decodes.2.2 argsPC_A (p.keepsCode textA) activeA
  obtain ⟨_, argB⟩ := fragment_replay updateSetup_decodes.2.2 argsPC_B (q.keepsCode textB) activeB
  have uSP := fa.stack.symm.trans (xt.trans fb.stack)
  have obs := updateTail_tracePublic (argsPC_A.trans argsPC_B.symm) uSP
  have matched := argA.decoded_events.trans (obs.trans argB.decoded_events.symm)
  have forms := localLinkedForms (checkStraightLine_permitted updateSetup_decodes.2.2)
  have stepsA := LinkedReplay.from argA forms
  have stepsB := matched.symm ▸ LinkedReplay.from argB forms
  let n := (s.readReg64 .x21).toNat % 128
  have count : (t.readReg64 .x21).toNat % 128 = n := congrArg (fun w : Word => w.toNat % 128) sizeWord.symm
  have grantsB : CopyGrants y n := count ▸ updateCopyGrants t right readyB
  have grantsA := updateCopyGrants s left readyA
  obtain ⟨_, copiedA, copiedB⟩ := copy_tracePublic n grantsA grantsB copyPC_A copyPC_B
    (stepsA.keepsCode (p.keepsCode textA)) (stepsB.keepsCode (q.keepsCode textB)) activeA activeB xt xs xd
  have copyBound : n < 128 := Nat.mod_lt _ (by decide)
  have localCopy : (seedCopyCode n ++ seedCopyTest).all Crypto.Poly1305.ARM64.localInstruction = true := by
    have ending : seedCopyTest.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [seedCopyCode_local, ending]
  have lastA := LinkedReplay.from copiedA (localLinkedForms localCopy)
  have lastB := LinkedReplay.from copiedB (localLinkedForms localCopy)
  have finalB : copyBuffer y n = callerUpdateBody b.view b.message := by
    change copyBuffer y n = copyBuffer y ((t.readReg64 .x21).toNat % 128)
    rw [count]
  refine ⟨_, (p.append stepsA).append lastA, finalB ▸ (q.append stepsB).append lastB, ?_⟩
  simp only [List.length_append, argA.event_count, copiedA.event_count, copyCodeLength]
  have aLen : updateTailArgsCode.length = 2 := rfl
  have bLen : seedCopyTest.length = 1 := rfl
  omega

end Crypto.SHA512OneShot.ARM64
