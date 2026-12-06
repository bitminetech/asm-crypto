import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame
import Proofs.SHA512Block.ARM64SeedFinalReference
import Proofs.SHA512Block.ARM64SeedFrameTrace
import Proofs.SHA512Block.ARM64SeedPadTrace
import Proofs.SHA512Block.ARM64OneBlockTrace
import Proofs.SHA512Block.ARM64SeedDigestTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents enter_code)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem fragmentObserved {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} (checked : checkStraightLine seedFinalProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (mapped : (seedFinalProgram base).CodeLoaded s.mem)
    (alive : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, native⟩ := fragment_replay checked pc mapped alive
  exact native.decoded_events ▸ LinkedReplay.from native (localLinked (checkStraightLine_permitted checked))

private theorem seedArgs_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents finalArgs s = decodedEvents finalArgs t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem finalSavedPC (s : Arm64.State) (a : SeedFrameGrants s) :
    (finalSaved s).pc = s.pc + 28#64 :=
  congrArg Arm64.State.pc (enter_code s 96#64 a.aligned a.bottom a.write)

private theorem finalStartedSP (s : Arm64.State) (a : SeedFrameGrants s) :
    (finalStarted s).sp = s.sp - 96#64 := by
  have saved := seedFrame_enter .finalize s a
  exact (finalArgs_effect (finalSaved s)).stack.trans (by simpa only [SeedRoutine.locals, BitVec.sub_zero] using saved.stack)

private theorem seedStart_tracePublic {base s t} (a : SeedFrameGrants s) (b : SeedFrameGrants t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ e, LinkedReplay s e (finalStarted s) ∧ LinkedReplay t e (finalStarted t) ∧ e.length = SeedRoutine.finalize.save.length + finalArgs.length := by
  have p := seedFrame_enter .finalize s a
  have q := seedFrame_enter .finalize t b
  have save := seedFrame_savePublic .finalize a b (pcS.trans pcT.symm) sp
  have check : checkStraightLine seedFinalProgram 0 SeedRoutine.finalize.save = true := seedFrames_decodes .finalize |>.1
  have startS := fragmentObserved check (by simpa using pcS) textS (p.status.trans aliveS)
  have startT := fragmentObserved check (by simpa using pcT) textT (q.status.trans aliveT)
  have siteS := (finalSavedPC s a).trans (congrArg (· + 28#64) pcS)
  have siteT := (finalSavedPC t b).trans (congrArg (· + 28#64) pcT)
  have setup : checkStraightLine seedFinalProgram 28 finalArgs = true := by decide +kernel
  have r := finalArgs_effect (finalSaved s)
  have u := finalArgs_effect (finalSaved t)
  have argsS := fragmentObserved setup siteS (startS.keepsCode textS) (r.status.trans (p.status.trans aliveS))
  have argsT := fragmentObserved setup siteT (startT.keepsCode textT) (u.status.trans (q.status.trans aliveT))
  have matchSP : (finalSaved s).sp = (finalSaved t).sp :=
    p.stack.trans ((congrArg (fun p => p - 96#64 - SeedRoutine.finalize.locals) sp).trans q.stack.symm)
  have same := seedArgs_public (siteS.trans siteT.symm) matchSP
  exact ⟨_, startS.append argsS, (save.symm ▸ startT).append (same.symm ▸ argsT), by simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

private theorem boundary_callPublic {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents compressionArgs s ++ [instructionObservation compressionBL (runDecoded compressionArgs s)] =
      decodedEvents compressionArgs t ++ [instructionObservation compressionBL (runDecoded compressionArgs t)] := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 76#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64 + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64 + 76#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

set_option maxRecDepth 8192 in
theorem seedFinal_runThroughBlock_count {base s t} (a : SeedFinalPlacement base s) (b : SeedFinalPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ e, LinkedReplay s e (finalBlockReturned (finalStarted s)) ∧
      LinkedReplay t e (finalBlockReturned (finalStarted t)) ∧ e.length ≤ 16384 := by
  let u := finalStarted s
  let v := finalStarted t
  have fS := finalStart_replays base s a.prologue pcS textS aliveS
  have fT := finalStart_replays base t b.prologue pcT textT aliveT
  obtain ⟨_, startS, startT, startCount⟩ := seedStart_tracePublic a.prologue b.prologue pcS pcT textS textT aliveS aliveT sp
  have pS := finalStart_effect s a.prologue
  have pT := finalStart_effect t b.prologue
  have uSp := (finalStartedSP s a.prologue).trans ((congrArg (· - 96#64) sp).trans (finalStartedSP t b.prologue).symm)
  have ctx' := pS.1.trans (ctx.trans pT.1.symm)
  have buf' := pS.2.2.trans ((congrArg (· + 72#64) ctx).trans pT.2.2.symm)
  have loadedS := startS.keepsCode textS
  have loadedT := startT.keepsCode textT
  obtain ⟨_, padS, padT⟩ := seedPad_tracePublic a.body.padding b.body.padding fS.2.1 fT.2.1 loadedS loadedT
    fS.2.2 fT.2.2 uSp ctx' buf'
  have midS := startS.append (LinkedReplay.from padS (localLinked seedPadTraceCode_local))
  have midT := startT.append (LinkedReplay.from padT (localLinked seedPadTraceCode_local))
  have padPCs := (finalPadLength_replays base u a.body.padding fS.2.1 loadedS fS.2.2).2
  have padPCt := (finalPadLength_replays base v b.body.padding fT.2.1 loadedT fT.2.2).2
  have afterPadSP := (finalPadLength_stack u a.body.padding).trans (uSp.trans (finalPadLength_stack v b.body.padding).symm)
  have readyS := seedFinal_replays base s a pcS textS aliveS
  have readyT := seedFinal_replays base t b pcT textT aliveT
  have check : checkStraightLine seedFinalProgram 152 compressionArgs = true := by decide +kernel
  have argsLive (x : Arm64.State) : (runDecoded compressionArgs x).status = x.status := rfl
  have argsS := fragmentObserved check padPCs (midS.keepsCode textS) ((argsLive _).trans padS.done_running)
  have argsT := fragmentObserved check padPCt (midT.keepsCode textT) ((argsLive _).trans padT.done_running)
  have bl : ([compressionBL] : List Arm64.Instr).all linkedInstruction = true := by decide +kernel
  have callS := argsS.append (LinkedReplay.from readyS.call bl)
  have callT := argsT.append (LinkedReplay.from readyT.call bl)
  have prep := boundary_callPublic (padPCs.trans padPCt.symm) afterPadSP
  have viewS := finalBlock_callView u
  have viewT := finalBlock_callView v
  have blockPCs : (finalBlockEntry u).pc = base + 240#64 := by
    rw [show (finalBlockEntry u).pc = _ from viewS.pc, padPCs, BitVec.add_assoc]
    rfl
  have blockPCt : (finalBlockEntry v).pc = base + 240#64 := by
    rw [show (finalBlockEntry v).pc = _ from viewT.pc, padPCt, BitVec.add_assoc]
    rfl
  have enteredSP := viewS.stack.trans (afterPadSP.trans viewT.stack.symm)
  have pPtr := finalPadLength_pointers u a.body.padding
  have qPtr := finalPadLength_pointers v b.body.padding
  have src := viewS.buffer.trans (pPtr.2.2.trans (buf'.trans (qPtr.2.2.symm.trans viewT.buffer.symm)))
  have hash := viewS.context.trans (pPtr.1.trans (ctx'.trans (qPtr.1.symm.trans viewT.context.symm)))
  have lr := viewS.link.trans ((congrArg (· + 16#64) (padPCs.trans padPCt.symm)).trans viewT.link.symm)
  obtain ⟨_, bodyS, bodyT⟩ := oneBlock_tracePublic a.body.words b.body.words blockPCs blockPCt a.body.blockCode b.body.blockCode
    readyS.call.done_running readyT.call.done_running enteredSP src hash lr
  have forms : (blockEntry ++ compressorTraceCode ++ blockReturn).all linkedInstruction = true := by
    have block : (blockEntry ++ compressorTraceCode ++ blockReturn).all Crypto.Poly1305.ARM64.localInstruction = true := by
      decide +kernel
    exact localLinked block
  refine ⟨_, (midS.append callS).append (LinkedReplay.from bodyS forms),
    (midT.append (prep.symm ▸ callT)).append (LinkedReplay.from bodyT forms), ?_⟩
  have budget : SeedRoutine.finalize.save.length + finalArgs.length + seedPadTraceCode.length + compressionArgs.length + 1 +
      (blockEntry ++ compressorTraceCode ++ blockReturn).length ≤ 16384 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, startCount, padS.decoded_events,
    bodyS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length] at *
  omega

private theorem digestInitialize_control (s : Arm64.State) :
    let out := runDecoded digestInitialize s
    out.pc = s.pc + 4#64 ∧ out.sp = s.sp ∧ out.status = s.status := ⟨rfl, rfl, rfl⟩

private theorem digestInitialize_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents digestInitialize s = decodedEvents digestInitialize t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem seedStatus_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents seedStatusZero s = decodedEvents seedStatusZero t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem finalBlock_exitPC {base s} (path : SeedFinalPlacement base s)
    (pc : s.pc = base)
    (text : (seedFinalProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    (finalBlockReturned (finalStarted s)).pc = base + 168#64 := by
  let u := finalStarted s
  have f := finalStart_replays base s path.prologue pc text live
  have startCode := f.1.keepCode text
  have prepared := finalPadLength_replays base u path.body.padding f.2.1 startCode f.2.2
  have call := finalBlock_callView u
  have result := runOneBlock_result (finalBlockEntry u) path.body.words
  rw [show (finalBlockReturned u).pc = _ from result.returns, call.link, prepared.2, BitVec.add_assoc]
  rfl

private theorem finalBlock_entrySP {base s} (path : SeedFinalPlacement base s) :
    (finalBlockEntry (finalStarted s)).sp = s.sp - 96#64 :=
  (finalBlock_callView (finalStarted s)).stack.trans ((finalPadLength_stack _ path.body.padding).trans (finalStartedSP s path.prologue))

private theorem finalBlock_hash {base s} (path : SeedFinalPlacement base s) :
    hashAddress (finalBlockEntry (finalStarted s)) = s.readReg64 .x0 :=
  (finalBlock_callView (finalStarted s)).context.trans ((finalPadLength_pointers _ path.body.padding).1.trans
    (finalStart_effect s path.prologue).1)

private theorem finalDigestExitPC {base s} (path : SeedFinalPlacement base s) :
    (finalEmitted (finalStarted s)).pc = (finalEmitStart (finalStarted s)).pc + 24#64 := by
  have digest := emitDigest_effect (finalEmitStart (finalStarted s)) path.body.digest 8 (by decide)
  exact digest.pc

private theorem finalReplay_running {s out es} (r : LinkedReplay s es out) : out.status = .Running := by
  induction r with
  | nil _ running => exact running
  | step _ _ _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem seedFinal_emitPublic {base s t} (a : SeedFinalPlacement base s) (b : SeedFinalPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base) (textS : (seedFinalProgram base).CodeLoaded s.mem)
    (textT : (seedFinalProgram base).CodeLoaded t.mem) (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (ctx : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1)
    {events : List InstructionObservation}
    (blockS : LinkedReplay s events (finalBlockReturned (finalStarted s)))
    (blockT : LinkedReplay t events (finalBlockReturned (finalStarted t))) :
    ∃ e, LinkedReplay s e (finalEmitted (finalStarted s)) ∧
      LinkedReplay t e (finalEmitted (finalStarted t)) ∧
      (finalEmitStart (finalStarted s)).pc = base + 172#64 ∧
      (finalEmitStart (finalStarted t)).pc = base + 172#64 ∧
      (finalEmitted (finalStarted s)).sp = (finalEmitted (finalStarted t)).sp ∧ e.length ≤ events.length + 128 := by
  let u := finalStarted s
  let v := finalStarted t
  let backS := finalBlockReturned u
  let backT := finalBlockReturned v
  have basePCs := finalBlock_exitPC a pcS textS aliveS
  have basePCt := finalBlock_exitPC b pcT textT aliveT
  have stackS := (runOneBlock_result _ a.body.words).stack.trans (finalBlock_entrySP a)
  have stackT := (runOneBlock_result _ b.body.words).stack.trans (finalBlock_entrySP b)
  have afterSP : backS.sp = backT.sp := stackS.trans ((congrArg (· - 96#64) sp).trans stackT.symm)
  have iS := digestInitialize_control backS
  have iT := digestInitialize_control backT
  have initCheck : checkStraightLine seedFinalProgram 168 digestInitialize = true := by decide +kernel
  have initS := fragmentObserved initCheck basePCs (blockS.keepsCode textS) (iS.2.2.trans (finalReplay_running blockS))
  have initT := fragmentObserved initCheck basePCt (blockT.keepsCode textT) (iT.2.2.trans (finalReplay_running blockT))
  have initEqual := digestInitialize_public (basePCs.trans basePCt.symm) afterSP
  have pS := finalEmitStart_pointers u a.body.padding a.body.words
  have pT := finalEmitStart_pointers v b.body.padding b.body.words
  have ptr := pS.1.trans ((finalBlock_hash a).trans (ctx.trans ((finalBlock_hash b).symm.trans pT.1.symm)))
  have dstS := pS.2.trans (finalStart_effect s a.prologue).2.1
  have dstT := pT.2.trans (finalStart_effect t b.prologue).2.1
  have emitSP : (finalEmitStart u).sp = (finalEmitStart v).sp := iS.2.1.trans (afterSP.trans iT.2.1.symm)
  have emitPCs : (finalEmitStart u).pc = base + 172#64 := by
    rw [show (finalEmitStart u).pc = _ from iS.1, basePCs, BitVec.add_assoc]
    rfl
  have emitPCt : (finalEmitStart v).pc = base + 172#64 := by
    rw [show (finalEmitStart v).pc = _ from iT.1, basePCt, BitVec.add_assoc]
    rfl
  have readyS := initS.keepsCode (blockS.keepsCode textS)
  have readyT := initT.keepsCode (blockT.keepsCode textT)
  obtain ⟨_, emitS, emitT⟩ := digestLoop_tracePublic a.body.digest b.body.digest emitPCs emitPCt readyS readyT
    (finalReplay_running initS) (finalReplay_running initT) emitSP ptr (dstS.trans (dst.trans dstT.symm)) 8 (by decide)
  have emitForms := localLinked (digestLoopCode_local 8)
  have eS := emitDigest_effect (finalEmitStart u) a.body.digest 8 (by decide)
  have eT := emitDigest_effect (finalEmitStart v) b.body.digest 8 (by decide)
  have nativeS := LinkedReplay.from emitS emitForms
  have nativeT := LinkedReplay.from emitT emitForms
  exact ⟨_, (blockS.append initS).append nativeS,
    (blockT.append (initEqual.symm ▸ initT)).append nativeT,
    emitPCs, emitPCt, eS.stack.trans (emitSP.trans eT.stack.symm),
    by simp only [List.length_append, emitS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]
       have budget : digestInitialize.length + (digestLoopCode 8).length ≤ 128 := by decide +kernel
       omega⟩

private theorem finalRestore_fragmentPublic {base : Word} {s t u v : Arm64.State}
    (frameS : SeedFrameReturn .finalize s (finalReturning u))
    (frameT : SeedFrameReturn .finalize t (finalReturning v))
    (textS : (seedFinalProgram base).CodeLoaded u.mem) (textT : (seedFinalProgram base).CodeLoaded v.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (pcS : u.pc = base + 196#64) (pcT : v.pc = base + 196#64) (sameSP : u.sp = v.sp) :
    ∃ es, LinkedReplay u es (runDecoded SeedRoutine.finalize.restore (finalReturning u)) ∧
      LinkedReplay v es (runDecoded SeedRoutine.finalize.restore (finalReturning v)) ∧ es.length ≤ 128 := by
  have finalCheck : checkStraightLine seedFinalProgram 196 seedStatusZero = true := by decide +kernel
  have copyS := fragmentObserved finalCheck pcS textS (frameS.status.trans aliveS)
  have copyT := fragmentObserved finalCheck pcT textT (frameT.status.trans aliveT)
  have zeroEqual := seedStatus_public (pcS.trans pcT.symm) sameSP
  have advance {x : Arm64.State} (pc : x.pc = base + 196#64) :
      (finalReturning x).pc = base + 200#64 := by
    change x.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have returnPCs := advance pcS
  have returnPCt := advance pcT
  have back := seedFrame_restorePublic .finalize frameS frameT (returnPCs.trans returnPCt.symm) sp lr
  have lastS := fragmentObserved (seedFrames_decodes .finalize).2 returnPCs (copyS.keepsCode textS)
    ((seedFrame_leave .finalize s _ frameS).status.trans aliveS)
  have lastT := fragmentObserved (seedFrames_decodes .finalize).2 returnPCt (copyT.keepsCode textT)
    ((seedFrame_leave .finalize t _ frameT).status.trans aliveT)
  exact ⟨_, copyS.append lastS, (zeroEqual.symm ▸ copyT).append (back.symm ▸ lastT),
    by simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

private theorem finalReturned_shape (s : Arm64.State) :
    seedFinalReturned s = runDecoded SeedRoutine.finalize.restore
      (finalReturning (finalEmitted (finalStarted s))) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedFinal_linkedTracePublic_count {base s t} (a : SeedFinalPlacement base s) (b : SeedFinalPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base) (textS : (seedFinalProgram base).CodeLoaded s.mem)
    (textT : (seedFinalProgram base).CodeLoaded t.mem) (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (ctx : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay s e (seedFinalReturned s) ∧ LinkedReplay t e (seedFinalReturned t) ∧ e.length ≤ 16640 := by
  obtain ⟨_, blockS, blockT, blockCount⟩ := seedFinal_runThroughBlock_count a b pcS pcT textS textT aliveS aliveT sp ctx
  obtain ⟨_, emitS, emitT, emitPCs, emitPCt, emitSP, emitCount⟩ :=
    seedFinal_emitPublic a b pcS pcT textS textT aliveS aliveT sp ctx dst blockS blockT
  have endPC {q} (path : SeedFinalPlacement base q)
      (pc : (finalEmitStart (finalStarted q)).pc = base + 172#64) :
      (finalEmitted (finalStarted q)).pc = base + 196#64 := by
    rw [finalDigestExitPC path, pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, tailS, tailT, tailCount⟩ := finalRestore_fragmentPublic a.epilogue b.epilogue
    (emitS.keepsCode textS) (emitT.keepsCode textT) aliveS aliveT sp lr (endPC a emitPCs) (endPC b emitPCt) emitSP
  rw [finalReturned_shape s, finalReturned_shape t]
  exact ⟨_, emitS.append tailS, emitT.append tailT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem seedFinal_runThroughBlock {base s t} (a : SeedFinalPlacement base s) (b : SeedFinalPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ e, LinkedReplay s e (finalBlockReturned (finalStarted s)) ∧
      LinkedReplay t e (finalBlockReturned (finalStarted t)) := by
  obtain ⟨e, a', b', _⟩ := seedFinal_runThroughBlock_count a b pcS pcT textS textT aliveS aliveT sp ctx
  exact ⟨e, a', b'⟩

set_option maxRecDepth 8192 in
theorem seedFinal_linkedTracePublic {base s t} (a : SeedFinalPlacement base s) (b : SeedFinalPlacement base t)
    (pcS : s.pc = base) (pcT : t.pc = base) (textS : (seedFinalProgram base).CodeLoaded s.mem)
    (textT : (seedFinalProgram base).CodeLoaded t.mem) (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (ctx : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay s e (seedFinalReturned s) ∧ LinkedReplay t e (seedFinalReturned t) := by
  obtain ⟨e, a', b', _⟩ := seedFinal_linkedTracePublic_count a b pcS pcT textS textT aliveS aliveT sp ctx dst lr
  exact ⟨e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
