import Proofs.SHA512Blocks.ARM64OrdinaryInit

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted localInstruction)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)

private theorem initLink {base : Word} {s : Arm64.State} (stage : InitStages base s) :
    (initEntry s).readReg64 .lr = base + 48#64 := by
  have shape (u : Arm64.State) :
      (runDecoded [initBranch] u).readReg64 .lr = (runDecoded [initBranch] u).pc - 64#64 := by
    change u.pc + 4#64 = u.pc + 68#64 - 64#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have exactShape : (initEntry s).readReg64 .lr = (initEntry s).pc - 64#64 :=
    shape (wrapperInitSite s)
  rw [exactShape, stage.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem updateDispatch {base : Word} {s : Arm64.State}
    (code : (wrapper base).CodeLoaded (initialized s).mem)
    (pc : (initialized s).pc = base + 48#64)
    (live : (initialized s).status = .Running) :
    LinkedPath (initialized s) (updateEntry s) ∧
      (updateEntry s).pc = base + 160#64 ∧ (updateEntry s).status = .Running ∧
      ∀ image : Arm64.Program, image.CodeLoaded (initialized s).mem → image.CodeLoaded (updateEntry s).mem := by
  have ready := argumentViews (initialized s)
  have siteLive := ready.1.2.trans live
  have sitePC : (updateSite s).pc = base + 56#64 := stepPosition _ _ _ ready.1.1 pc
  obtain ⟨_, args⟩ := fragment_replay wrapper_update_args pc code siteLive
  have allowed := checkStraightLine_permitted wrapper_update_args
  have branch := checked_branch (off := 56) (by decide) sitePC wrapper_calls.2.1
    (args.keeps_code allowed code) siteLive
  have linked := branch_effect (updateSite s) 104#64
  have target : (updateEntry s).pc = base + 160#64 := stepPosition _ _ _ linked.target sitePC
  refine ⟨(LinkedPath.from args (linkLocal allowed)).trans (LinkedPath.from branch (by decide +kernel)),
    target, linked.status.trans siteLive, ?_⟩
  intro image before
  have memory : (updateEntry s).mem = (updateSite s).mem := linked.memory
  exact memory.symm ▸ keepOtherCode args allowed before

private theorem updateRegisters (s : Arm64.State) (ready : SeedFrameGrants s)
    (ops : Crypto.SHA512.ARM64.Operands (initEntry s)) :
    (updateEntry s).sp = s.sp - 304#64 ∧
    (updateEntry s).readReg64 .x0 = s.sp - 304#64 ∧
    (updateEntry s).readReg64 .x1 = s.readReg64 .x0 := by
  let init := initEntry s
  let after := initialized s
  have frame := seedFrame_enter .wrapper s ready
  have initial : init.readReg64 .x19 = s.readReg64 .x0 := by
    have load (t : Arm64.State) :
        (runDecoded [initBranch] (runDecoded wrapperInitArgs t)).readReg64 .x19 = t.readReg64 .x0 := by
      simp (config := {decide := true}) [initBranch, updateBranch, wrapperInitArgs, runDecoded,
        Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
        Arm64.execAddSubImm, Arm64.evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, Arm64.State.readReg64,
        Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
        Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    exact (load (wrapperSaved s)).trans frame.first
  have kept : after.readReg64 .x19 = init.readReg64 .x19 :=
    (Crypto.SHA512.ARM64.arm_frame init).regs 19 (by decide)
  have stack : after.sp = s.sp - 304#64 :=
    (Crypto.SHA512.ARM64.arm_effect init ops).2.2.2.1.trans
      (initStack s ready)
  have args (u : Arm64.State) : let entered := runDecoded [updateBranch] (runDecoded wrapperUpdateArgs u)
      entered.sp = u.sp ∧ entered.readReg64 .x0 = u.sp ∧ entered.readReg64 .x1 = u.readReg64 .x19 := by
    simp (config := {decide := true}) [initBranch, updateBranch, wrapperUpdateArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  exact ⟨(args after).1.trans stack, (args after).2.1.trans stack, (args after).2.2.trans (kept.trans initial)⟩

structure OrdinaryUpdateStage (base : Word) (s : Arm64.State) : Prop where
  path : LinkedPath s (updateEntry s)
  text : (Caller.update (base + 160#64)).CodeLoaded (updateEntry s).mem
  pc : (updateEntry s).pc = base + 160#64
  running : (updateEntry s).status = .Running
  stack : (updateEntry s).sp = s.sp - 304#64
  context : (updateEntry s).readReg64 .x0 = s.sp - 304#64
  descriptor : (updateEntry s).readReg64 .x1 = s.readReg64 .x0
  count : (updateEntry s).mem.read64 (s.sp - 304#64 + 64#64) = 0#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryUpdateStage {base : Word} (call : Invocation base) : OrdinaryUpdateStage base call.view := by
  let s := call.view
  let init := initEntry s
  have stage := initStages call
  have wrapperFit (a : Word) : 0 + (wrapper a).code.length ≤ 2352 := by
    change 0 + (wrapper 0#64).code.length ≤ 2352
    decide +kernel
  have updateFit (a : Word) : 160 + (Caller.update a).code.length ≤ 2352 := by
    change 160 + (Caller.update 0#64).code.length ≤ 2352
    decide +kernel
  have wrapperCode := call.codeSlice (wrapper base) 0 (by change base = base + 0#64; simp)
    (wrapperFit _) call.caller.image.wrapper
  have updateCode := call.codeSlice (Caller.update (base + 160#64)) 160 rfl
    (updateFit _) call.caller.image.update
  obtain ⟨_, native⟩ := seedInit_replays (base + 112#64) init stage.operands stage.pc stage.text stage.running
  have initForms : Crypto.SHA512.ARM64Ops.all localInstruction = true := by decide +kernel
  have first := stage.path.trans (LinkedPath.from native (linkLocal initForms))
  have wrapperReady := keepOtherCode native initForms (stage.preservesText _ wrapperCode)
  have effect := Crypto.SHA512.ARM64.arm_effect init stage.operands
  obtain ⟨next, pc, live, preserve⟩ := updateDispatch wrapperReady (effect.2.2.1.trans (initLink stage))
    (effect.2.2.2.2.trans stage.running)
  have updateReady := preserve _ (keepOtherCode native initForms (stage.preservesText _ updateCode))
  have regs := updateRegisters s stage.frame stage.operands
  refine ⟨first.trans next, updateReady, pc, live, regs.1, regs.2.1, regs.2.2, ?_⟩
  have mem (t : Arm64.State) : (runDecoded [updateBranch] (runDecoded wrapperUpdateArgs t)).mem = t.mem := rfl
  rw [show (updateEntry s).mem = _ from mem (initialized s), show (initialized s).mem = _ from effect.1,
    Crypto.SHA512.ARM64.buffer, show init.readReg64 .x0 = init.sp from initContext s, show init.sp = _ from initStack s stage.frame]
  exact writeWords_word _ _ _ 9 8 (by decide) (by decide)

end Crypto.SHA512Blocks.ARM64.Caller
