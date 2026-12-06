import Proofs.SHA512OneShot.ARM64CallerInit
import Proofs.SHA512Block.ARM64SeedInitTrace
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted localInstruction)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay linkedInstruction)

private theorem localLinked {code : List Arm64.Instr} (forms : code.all localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem initLink {base : Word} {s : Arm64.State} (stage : CallerInitStages base s) :
    (wrapperInitEntry s).readReg64 .lr = base + 48#64 := by
  have shape (u : Arm64.State) :
      (wrapperCallee .init u).readReg64 .lr = (wrapperCallee .init u).pc - 64#64 := by
    change u.pc + 4#64 = u.pc + 68#64 - 64#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have exactShape : (wrapperInitEntry s).readReg64 .lr = (wrapperInitEntry s).pc - 64#64 :=
    shape (wrapperInitSite s)
  rw [exactShape, stage.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem updatePath {base : Word} {s : Arm64.State}
    (code : (seedWrapperProgram base).CodeLoaded (wrapperInitialized s).mem)
    (pc : (wrapperInitialized s).pc = base + 48#64)
    (live : (wrapperInitialized s).status = .Running) :
    LinkedPath (wrapperInitialized s) (wrapperUpdateEntry s) ∧
      (wrapperUpdateEntry s).pc = base + 160#64 ∧ (wrapperUpdateEntry s).status = .Running := by
  have argsLive := (nextArguments_control (wrapperInitialized s)).1.2.trans live
  obtain ⟨_, args⟩ := fragment_replay wrapperArgs_decodes.2.1 pc code argsLive
  have site : (wrapperUpdateSite s).pc = base + 56#64 := by
    rw [show (wrapperUpdateSite s).pc = _ from (nextArguments_control (wrapperInitialized s)).1.1,
      pc, BitVec.add_assoc]
    rfl
  obtain ⟨branch, linked⟩ := wrapperCall_replays .update base (wrapperUpdateSite s) site
    (args.keeps_code (checkStraightLine_permitted wrapperArgs_decodes.2.1) code) argsLive
  exact ⟨(LinkedPath.from args (localLinked (checkStraightLine_permitted wrapperArgs_decodes.2.1))).trans
    (LinkedPath.from branch (by decide +kernel)), linked.entry, linked.status.trans argsLive⟩

private theorem updateRegisters (s : Arm64.State) (ready : SeedFrameGrants s)
    (ops : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s)) :
    (wrapperUpdateEntry s).sp = s.sp - 304#64 ∧
    (wrapperUpdateEntry s).readReg64 .x0 = s.sp - 304#64 ∧
    (wrapperUpdateEntry s).readReg64 .x1 = s.readReg64 .x0 := by
  let init := wrapperInitEntry s
  let after := wrapperInitialized s
  have frame := seedFrame_enter .wrapper s ready
  have initial : init.readReg64 .x19 = s.readReg64 .x0 := by
    have load (t : Arm64.State) :
        (wrapperCallee .init (runDecoded wrapperInitArgs t)).readReg64 .x19 = t.readReg64 .x0 := by
      simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperInitArgs, runDecoded,
        Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
        Arm64.execAddSubImm, Arm64.evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, Arm64.State.readReg64,
        Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
        Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    exact (load (wrapperSaved s)).trans frame.first
  have kept : after.readReg64 .x19 = init.readReg64 .x19 :=
    (Crypto.SHA512.ARM64.arm_frame init).regs 19 (by decide)
  have stack : after.sp = s.sp - 304#64 :=
    (Crypto.SHA512.ARM64.arm_effect init ops).2.2.2.1.trans
      (Crypto.Ed25519.PublicKey.ARM64.wrapperLocalStack s ready)
  have args (u : Arm64.State) : let entered := wrapperCallee .update (runDecoded wrapperUpdateArgs u)
      entered.sp = u.sp ∧ entered.readReg64 .x0 = u.sp ∧ entered.readReg64 .x1 = u.readReg64 .x19 := by
    simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperUpdateArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  exact ⟨(args after).1.trans stack, (args after).2.1.trans stack, (args after).2.2.trans (kept.trans initial)⟩

structure CallerUpdateStage (base : Word) (s : Arm64.State) : Prop where
  path : LinkedPath s (wrapperUpdateEntry s)
  text : (SeedRoutine.update.image (base + 160#64)).CodeLoaded (wrapperUpdateEntry s).mem
  pc : (wrapperUpdateEntry s).pc = base + 160#64
  running : (wrapperUpdateEntry s).status = .Running
  stack : (wrapperUpdateEntry s).sp = s.sp - 304#64
  context : (wrapperUpdateEntry s).readReg64 .x0 = s.sp - 304#64
  descriptor : (wrapperUpdateEntry s).readReg64 .x1 = s.readReg64 .x0
  count : (wrapperUpdateEntry s).mem.read64 (s.sp - 304#64 + 64#64) = 0#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerUpdateStage {base : Word} (call : Invocation base) : CallerUpdateStage base call.view := by
  let s := call.view
  let init := wrapperInitEntry s
  have stage := callerInitStages call
  have wrapperFit (a : Word) : 0 + (seedWrapperProgram a).code.length ≤ 2256 := by
    change 0 + (seedWrapperProgram 0#64).code.length ≤ 2256
    decide +kernel
  have updateFit (a : Word) : 160 + (SeedRoutine.update.image a).code.length ≤ 2256 := by
    change 160 + (SeedRoutine.update.image 0#64).code.length ≤ 2256
    decide +kernel
  have wrapperCode := call.codeSlice (seedWrapperProgram base) 0 (by change base = base + 0#64; simp)
    (wrapperFit _) call.caller.image.wrapper
  have updateCode := call.codeSlice (SeedRoutine.update.image (base + 160#64)) 160 rfl
    (updateFit _) call.caller.image.update
  obtain ⟨_, native⟩ := seedInit_replays (base + 112#64) init stage.operands stage.pc stage.text stage.status
  obtain ⟨es, first⟩ := stage.path.trans (LinkedPath.from native (localLinked seedInit_localForms))
  have effect := Crypto.SHA512.ARM64.arm_effect init stage.operands
  obtain ⟨next, pc, live⟩ := updatePath (first.keepsCode wrapperCode) (effect.2.2.1.trans (initLink stage))
    (effect.2.2.2.2.trans stage.status)
  obtain ⟨events, trace⟩ := (show LinkedPath s (wrapperInitialized s) from ⟨es, first⟩).trans next
  have regs := updateRegisters s stage.frame stage.operands
  refine ⟨⟨events, trace⟩, trace.keepsCode updateCode, pc, live, regs.1, regs.2.1, regs.2.2, ?_⟩
  have mem (t : Arm64.State) : (wrapperCallee .update (runDecoded wrapperUpdateArgs t)).mem = t.mem := rfl
  rw [show (wrapperUpdateEntry s).mem = _ from mem (wrapperInitialized s), show (wrapperInitialized s).mem = _ from effect.1,
    Crypto.SHA512.ARM64.buffer, initContext, stage.stack]
  exact writeWords_word _ _ _ 9 8 (by decide) (by decide)

end Crypto.SHA512OneShot.ARM64
