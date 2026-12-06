import Proofs.SHA512Block.ARM64SeedCopyTrace
import Proofs.SHA512Block.ARM64SeedUpdateViewsTrace
import Proofs.SHA512Block.ARM64SeedFrameTrace
import Proofs.SHA512Block.ARM64SeedWrapperBuffer

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState enter_code)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

def seedUpdateTraceCode : List Arm64.Instr :=
  SeedRoutine.update.save ++ updateFrontCode ++ updateShortCode ++ updateTailArgsCode ++
    (seedCopyCode 32 ++ seedCopyTest) ++ seedStatusZero ++ SeedRoutine.update.restore

private theorem updateSavedPC (s : Arm64.State) (a : SeedFrameGrants s) :
    (updateSaved s).pc = s.pc + 28#64 :=
  congrArg Arm64.State.pc (enter_code s 96#64 a.aligned a.bottom a.write)

private theorem zeroStatus_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents seedStatusZero s = decodedEvents seedStatusZero t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem zeroStatus_control (s : Arm64.State) :
    let out := runDecoded seedStatusZero s
    out.pc = s.pc + 4#64 ∧ out.sp = s.sp ∧ out.status = s.status := ⟨rfl, rfl, rfl⟩

private theorem copied_status (s : Arm64.State) (a : SeedCopyGrants s) :
    (copySeedBuffer s).status = s.status :=
  (seedCopyTest_effect (seedCopyPrefix s 32)).status.trans (seedCopyPrefix_effect s a 32 (by decide)).status

private theorem copied_stack (s : Arm64.State) (a : SeedCopyGrants s) :
    (copySeedBuffer s).sp = s.sp :=
  (seedCopyTest_effect (seedCopyPrefix s 32)).stack.trans (seedCopyPrefix_effect s a 32 (by decide)).stack

private theorem updateFragment_observed {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} (checked : checkStraightLine SeedRoutine.update.image off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (mapped : (SeedRoutine.update.image base).CodeLoaded s.mem)
    (active : (runDecoded code s).status = .Running) :
    Replay (SeedRoutine.update.image base) s code (decodedEvents code s) (runDecoded code s) ∧
      (SeedRoutine.update.image base).CodeLoaded (runDecoded code s).mem := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc mapped active
  exact ⟨ran.decoded_events ▸ ran, ran.keeps_code (checkStraightLine_permitted checked) mapped⟩

structure UpdateSetupTrace (base : Word) (s : Arm64.State) : Prop where
  saved : Replay (SeedRoutine.update.image base) s SeedRoutine.update.save
    (decodedEvents SeedRoutine.update.save s) (updateSaved s)
  front : Replay (SeedRoutine.update.image base) (updateSaved s) updateFrontCode
    (decodedEvents updateFrontCode (updateSaved s)) (updateFrontDone s)
  short : Replay (SeedRoutine.update.image base) (updateFrontDone s) updateShortCode
    (decodedEvents updateShortCode (updateFrontDone s)) (updateShortDone s)
  tail : Replay (SeedRoutine.update.image base) (updateShortDone s) updateTailArgsCode
    (decodedEvents updateTailArgsCode (updateShortDone s)) (updateCopyStart s)
  savedPC : (updateSaved s).pc = base + 28#64
  frontPC : (updateFrontDone s).pc = base + 140#64
  shortPC : (updateShortDone s).pc = base + 164#64
  copyPC : (updateCopyStart s).pc = base + 172#64
  copyText : (SeedRoutine.update.image base).CodeLoaded (updateCopyStart s).mem
  copyLive : (updateCopyStart s).status = .Running

set_option maxRecDepth 8192 in
theorem updateSetup_fromGrants {base s} (prologue : SeedFrameGrants s) (operands : UpdateFrontGrants (updateSaved s)) (pc : s.pc = base)
    (text : (SeedRoutine.update.image base).CodeLoaded s.mem) (live : s.status = .Running) :
    UpdateSetupTrace base s := by
  have frame := seedFrame_enter .update s prologue
  have front := updateFront_effect (updateSaved s) operands
  have short := (updateShort_observed (updateFrontDone s) front.count).1
  have tail := updateTail_effect (updateFrontDone s) front.count
  have savedPC := (updateSavedPC s prologue).trans (congrArg (· + 28#64) pc)
  have frontPC : (updateFrontDone s).pc = base + 140#64 := by
    rw [show (updateFrontDone s).pc = _ from front.pc, savedPC, BitVec.add_assoc]
    rfl
  have shortPC : (updateShortDone s).pc = base + 164#64 := by
    rw [show (updateShortDone s).pc = _ from short.pc, frontPC, BitVec.add_assoc]
    rfl
  have copyPC : (updateCopyStart s).pc = base + 172#64 := by
    rw [show (updateCopyStart s).pc = _ from tail.pc, frontPC, BitVec.add_assoc]
    rfl
  have savedLive := frame.status.trans live
  have frontLive := front.status.trans savedLive
  have shortLive := short.status.trans frontLive
  have tailLive := tail.status.trans frontLive
  have first := updateFragment_observed (seedFrames_decodes .update).1 (by simpa using pc) text savedLive
  have second := updateFragment_observed updateSetup_decodes.1 savedPC first.2 frontLive
  have third := updateFragment_observed updateSetup_decodes.2.1 frontPC second.2 shortLive
  have fourth := updateFragment_observed updateSetup_decodes.2.2 shortPC third.2 tailLive
  exact ⟨first.1, second.1, third.1, fourth.1, savedPC, frontPC, shortPC, copyPC, fourth.2, tailLive⟩

theorem updateSetup_observed {base s} (a : SeedUpdatePlacement s) (pc : s.pc = base)
    (text : (SeedRoutine.update.image base).CodeLoaded s.mem) (live : s.status = .Running) :
    UpdateSetupTrace base s :=
  updateSetup_fromGrants a.prologue a.front pc text live

private theorem updateCopyShape {s : Arm64.State} (a : SeedUpdatePlacement s) :
    (updateCopyStart s).sp = s.sp - 96#64 ∧
      (updateCopyStart s).readReg64 .x11 = s.readReg64 .x0 + 72#64 ∧
      (updateCopyStart s).readReg64 .x20 =
        s.readReg64 .x1 + (updateSaved s).mem.read64 (s.readReg64 .x1 + 8#64) := by
  have f := seedFrame_enter .update s a.prologue
  have front := updateFront_effect (updateSaved s) a.front
  have tail := updateTail_effect (updateFrontDone s) front.count
  have stack : (updateSaved s).sp = s.sp - 96#64 := by simpa only [SeedRoutine.locals, BitVec.sub_zero] using f.stack
  have desc : (updateSaved s).readReg64 .x1 = s.readReg64 .x1 := f.second
  refine ⟨tail.stack.trans (front.stack.trans stack), updateCopiedDestination s a, tail.source.trans ?_⟩
  rw [show (updateFrontDone s).readReg64 .x20 = _ from front.source, desc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedUpdate_tracePublic {base : Word} {s t : Arm64.State} (a : SeedUpdatePlacement s) (b : SeedUpdatePlacement t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (SeedRoutine.update.image base).CodeLoaded s.mem) (textT : (SeedRoutine.update.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (hash : s.readReg64 .x0 = t.readReg64 .x0) (desc : s.readReg64 .x1 = t.readReg64 .x1)
    (offset : (updateSaved s).mem.read64 (s.readReg64 .x1 + 8#64) =
      (updateSaved t).mem.read64 (t.readReg64 .x1 + 8#64))
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, Replay (SeedRoutine.update.image base) s seedUpdateTraceCode e (updateReturned s) ∧
      Replay (SeedRoutine.update.image base) t seedUpdateTraceCode e (updateReturned t) := by
  have l := updateSetup_observed a pcS textS liveS
  have r := updateSetup_observed b pcT textT liveT
  have begin := seedFrame_savePublic .update a.prologue b.prologue (pcS.trans pcT.symm) sp
  have fS := seedFrame_enter .update s a.prologue
  have fT := seedFrame_enter .update t b.prologue
  have fa := updateFront_effect (updateSaved s) a.front
  have fb := updateFront_effect (updateSaved t) b.front
  have savedSP : (updateSaved s).sp = (updateSaved t).sp :=
    fS.stack.trans ((congrArg (fun p => p - 96#64 - SeedRoutine.update.locals) sp).trans fT.stack.symm)
  have first := updateFront_tracePublic a.front b.front (l.savedPC.trans r.savedPC.symm) savedSP
    (fS.first.trans (hash.trans fT.first.symm)) (fS.second.trans (desc.trans fT.second.symm))
  have shortSP := fa.stack.trans (savedSP.trans fb.stack.symm)
  have short := updateShort_tracePublic fa.count fb.count (l.frontPC.trans r.frontPC.symm) shortSP
  have tailSP := (updateShort_observed _ fa.count).1.sp.trans (shortSP.trans (updateShort_observed _ fb.count).1.sp.symm)
  have tail := updateTail_tracePublic (l.shortPC.trans r.shortPC.symm) tailSP
  have v := updateCopyShape a
  have w := updateCopyShape b
  have copySP := v.1.trans ((congrArg (· - 96#64) sp).trans w.1.symm)
  have copySource := v.2.2.trans ((congrArg₂ (· + ·) desc offset).trans w.2.2.symm)
  have copyTarget := v.2.1.trans ((congrArg (· + 72#64) hash).trans w.2.1.symm)
  obtain ⟨_, copiedS, copiedT⟩ := seedCopy_tracePublic a.copy b.copy l.copyPC r.copyPC l.copyText r.copyText
    l.copyLive r.copyLive copySP copySource copyTarget
  have copyPC (v : Arm64.State) (p : SeedUpdatePlacement v) (next : (updateCopyStart v).pc = base + 172#64) :
      (updateCopied v).pc = base + 192#64 := by
    rw [show (updateCopied v).pc = _ from (copySeedBuffer_data _ p.copy).1, next, BitVec.add_assoc]
    rfl
  have copiedPCs := copyPC s a l.copyPC
  have copiedPCt := copyPC t b r.copyPC
  have copiedSP := (copied_stack _ a.copy).trans (copySP.trans (copied_stack _ b.copy).symm)
  have output := zeroStatus_public (copiedPCs.trans copiedPCt.symm) copiedSP
  have statusCheck : checkStraightLine SeedRoutine.update.image 192 seedStatusZero = true := by decide +kernel
  have copyForms : (seedCopyCode 32 ++ seedCopyTest).all Crypto.Poly1305.ARM64.localInstruction = true := by
    have x : seedCopyTest.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [seedCopyCode_local, x]
  have uS := zeroStatus_control (updateCopied s)
  have uT := zeroStatus_control (updateCopied t)
  have readyS := uS.2.2.trans ((copied_status _ a.copy).trans l.copyLive)
  have readyT := uT.2.2.trans ((copied_status _ b.copy).trans r.copyLive)
  have postS := updateFragment_observed statusCheck copiedPCs (copiedS.keeps_code copyForms l.copyText) readyS
  have postT := updateFragment_observed statusCheck copiedPCt (copiedT.keeps_code copyForms r.copyText) readyT
  have returningS : (updateReturning s).pc = base + 196#64 := by
    rw [show (updateReturning s).pc = _ from uS.1, copiedPCs, BitVec.add_assoc]
    rfl
  have returningT : (updateReturning t).pc = base + 196#64 := by
    rw [show (updateReturning t).pc = _ from uT.1, copiedPCt, BitVec.add_assoc]
    rfl
  have last := seedFrame_restorePublic .update a.epilogue b.epilogue (returningS.trans returningT.symm) sp lr
  have exitS := updateFragment_observed (seedFrames_decodes .update).2 returningS postS.2
    ((seedFrame_leave .update s _ a.epilogue).status.trans liveS)
  have exitT := updateFragment_observed (seedFrames_decodes .update).2 returningT postT.2
    ((seedFrame_leave .update t _ b.epilogue).status.trans liveT)
  exact ⟨_, ((((((l.saved.append l.front).append l.short).append l.tail).append copiedS).append postS.1).append exitS.1),
    (((((( (begin.symm ▸ r.saved).append (first.symm ▸ r.front)).append (short.symm ▸ r.short)).append (tail.symm ▸ r.tail)).append
      copiedT).append (output.symm ▸ postT.1)).append (last.symm ▸ exitT.1))⟩

end Crypto.SHA512Block.ARM64
