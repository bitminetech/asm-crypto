import Proofs.SHA512Blocks.ARM64OrdinaryResult
import Proofs.SHA512Block.ARM64SeedInitTrace
import Proofs.SHA512Block.ARM64SeedFrameTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public checkPublicFragment needsFlags)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.SHA512Block.ARM64

theorem callerCode {base : Word} (call : Invocation base) : (wrapper base).CodeLoaded call.view.mem := by
  refine call.codeSlice (wrapper base) 0 ?_ (by
    change 0 + (wrapper 0#64).code.length ≤ 2352
    decide +kernel) call.caller.image.wrapper
  change base = base + 0#64
  rw [BitVec.add_zero]

theorem publicArgs_trace {image : List (Array UInt8)} {base : Word} {off : Nat}
    {ops : List Arm64.Instr} {s t : Arm64.State}
    (checked : checkStraightLine (routineImage image) off ops = true)
    (noFlags : needsFlags ops = false) (forms : checkPublicFragment [] ops = true)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (codeS : (routineImage image base).CodeLoaded s.mem) (codeT : (routineImage image base).CodeLoaded t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running)
    (stack : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (runDecoded ops s) ∧ LinkedReplay t events (runDecoded ops t) ∧
      (runDecoded ops s).sp = (runDecoded ops t).sp ∧ events.length = ops.length := by
  obtain ⟨es, first⟩ := fragment_replay checked pcS codeS liveS
  obtain ⟨fs, second⟩ := fragment_replay checked pcT codeT liveT
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, stack, by simp⟩
  have same := replay_public first second known (by rw [noFlags]; intro h; exact Bool.noConfusion h) forms
  have allowed := linkLocal (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from first allowed, same.1.symm ▸ LinkedReplay.from second allowed, same.2.stack, first.event_count⟩

theorem publicCall_trace {image : List (Array UInt8)} {base : Word} {off : Nat} {delta : Word} {s t : Arm64.State}
    (checked : decodeAt (routineImage image) off = some (.bl delta))
    (fit : off < 2^64)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (codeS : (routineImage image base).CodeLoaded s.mem) (codeT : (routineImage image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (stack : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (runDecoded [.bl delta] s) ∧ LinkedReplay t events (runDecoded [.bl delta] t) ∧ events.length = 1 := by
  have one := checked_branch fit pcS checked codeS liveS
  have two := checked_branch fit pcT checked codeT liveT
  have same := congrArg (fun i => [i]) (call_observation_public delta (pcS.trans pcT.symm) stack)
  have forms : [Arm64.Instr.bl delta].all linkedInstruction = true := rfl
  exact ⟨_, LinkedReplay.from one forms,
    (congrArg (fun ev => LinkedReplay t ev (runDecoded [.bl delta] t)) same.symm).mp (LinkedReplay.from two forms), rfl⟩

set_option maxRecDepth 8192 in
private theorem ordinaryWrapperSave_trace {base : Word} (a b : Invocation base) (stack : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.view events (wrapperSaved a.view) ∧ LinkedReplay b.view events (wrapperSaved b.view) ∧ events.length = SeedRoutine.wrapper.save.length := by
  have x := (initStages a).frame
  have y := (initStages b).frame
  have pc (c : Invocation base) : c.view.pc = base + BitVec.ofNat 64 0 := by simpa using c.caller.entry
  obtain ⟨es, first⟩ := fragment_replay wrapper_save (pc a) (callerCode a)
    ((seedFrame_enter .wrapper a.view x).status.trans a.caller.running)
  obtain ⟨fs, second⟩ := fragment_replay wrapper_save (pc b) (callerCode b)
    ((seedFrame_enter .wrapper b.view y).status.trans b.caller.running)
  have same := first.decoded_events.trans ((seedFrame_savePublic .wrapper x y ((pc a).trans (pc b).symm) stack).trans
    second.decoded_events.symm)
  have forms := linkLocal (checkStraightLine_permitted wrapper_save)
  exact ⟨es, LinkedReplay.from first forms, same.symm ▸ LinkedReplay.from second forms, first.event_count⟩

set_option maxRecDepth 8192 in
theorem ordinaryThroughInit_trace {base : Word} (a b : Invocation base) (stack : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.view events (initialized a.view) ∧ LinkedReplay b.view events (initialized b.view) ∧ events.length ≤ 128 := by
  let s := a.view
  let t := b.view
  have initA := initStages a
  have initB := initStages b
  have position (c : Invocation base) : (wrapperSaved c.view).pc = base + 32#64 :=
    (wrapperSaved_pc _ (initStages c).frame).trans (congrArg (· + 32#64) c.caller.entry)
  have savedLive (c : Invocation base) : (wrapperSaved c.view).status = .Running :=
    (seedFrame_enter .wrapper c.view (initStages c).frame).status.trans c.caller.running
  have savedStack := (seedFrame_enter .wrapper s initA.frame).stack.trans
    ((congrArg (fun p : Word => p - 96#64 - SeedRoutine.wrapper.locals) stack).trans
      (seedFrame_enter .wrapper t initB.frame).stack.symm)
  obtain ⟨es, saveA, saveB, saveCount⟩ := ordinaryWrapperSave_trace a b stack
  have codeA := saveA.keepsCode (callerCode a)
  have codeB := saveB.keepsCode (callerCode b)
  have argsAlive (c : Invocation base) : (wrapperInitSite c.view).status = .Running :=
    (wrapperInitArgs_control (wrapperSaved c.view)).2.trans (savedLive c)
  obtain ⟨fs, argsA, argsB, sameSP, argsCount⟩ := publicArgs_trace wrapper_init_args (by decide +kernel)
    (by decide +kernel) (position a) (position b) codeA codeB (argsAlive a) (argsAlive b) savedStack
  have argsPC (c : Invocation base) : (wrapperInitSite c.view).pc = base + 44#64 :=
    stepPosition _ _ _ (wrapperInitArgs_control (wrapperSaved c.view)).1 (position c)
  obtain ⟨gs, callA, callB, callCount⟩ := publicCall_trace wrapper_calls.1 (by decide) (argsPC a) (argsPC b)
    (argsA.keepsCode codeA) (argsB.keepsCode codeB) (argsAlive a) (argsAlive b) sameSP
  have initSP := (initStack s initA.frame).trans ((congrArg (· - 304#64) stack).trans (initStack t initB.frame).symm)
  have link (c : Invocation base) : (initEntry c.view).readReg64 .lr = base + 48#64 := by
    rw [show (initEntry c.view).readReg64 .lr = _ from (branch_effect (wrapperInitSite c.view) 68#64).link,
      argsPC c, BitVec.add_assoc]
    rfl
  have known : PublicRegisters [0#5,30#5] (initEntry s) (initEntry t) := by
    refine ⟨initA.pc.trans initB.pc.symm, initSP, ?_⟩
    intro r used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl
    · exact (initContext s).trans (initSP.trans (initContext t).symm)
    · exact (link a).trans (link b).symm
  obtain ⟨hs, initLeft, initRight⟩ := seedInit_tracePublic initA.operands initB.operands initA.pc initB.pc initA.text
    initB.text initA.running initB.running known
  refine ⟨_, ((saveA.append argsA).append callA).append (LinkedReplay.from initLeft (linkLocal seedInit_localForms)),
    ((saveB.append argsB).append callB).append (LinkedReplay.from initRight (linkLocal seedInit_localForms)), ?_⟩
  simp only [List.length_append, saveCount, argsCount, callCount, initLeft.event_count]
  decide +kernel

private theorem ordinaryInitResultPC {base : Word} (c : Invocation base) :
    (initialized c.view).pc = base + 48#64 := by
  let s := c.view
  have frame := (initStages c).frame
  have site : (wrapperInitSite s).pc = base + 44#64 :=
    stepPosition _ _ _ (wrapperInitArgs_control (wrapperSaved s)).1
      ((wrapperSaved_pc s frame).trans (congrArg (· + 32#64) c.caller.entry))
  have link : (initEntry s).readReg64 .lr = (wrapperInitSite s).pc + 4#64 := (branch_effect (wrapperInitSite s) 68#64).link
  rw [show (initialized s).pc = _ from (Crypto.SHA512.ARM64.arm_effect (initEntry s) (initStages c).operands).2.2.1,
    link, site, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryThroughUpdateEntry_trace {base : Word} (a b : Invocation base) (stack : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.view events (updateEntry a.view) ∧ LinkedReplay b.view events (updateEntry b.view) ∧ events.length ≤ 160 := by
  obtain ⟨es, initA, initB, initCount⟩ := ordinaryThroughInit_trace a b stack
  have codeA := initA.keepsCode (callerCode a)
  have codeB := initB.keepsCode (callerCode b)
  have sameSP (c : Invocation base) : (initialized c.view).sp = c.view.sp - 304#64 := by
    have stage := initStages c
    exact (Crypto.SHA512.ARM64.arm_effect (initEntry c.view) stage.operands).2.2.2.1.trans (initStack c.view stage.frame)
  have stageStack := (sameSP a).trans ((congrArg (· - 304#64) stack).trans (sameSP b).symm)
  have live (c : Invocation base) : (updateSite c.view).status = .Running := by
    have init := initStages c
    exact (argumentViews (initialized c.view)).1.2.trans
      ((Crypto.SHA512.ARM64.arm_effect (initEntry c.view) init.operands).2.2.2.2.trans init.running)
  obtain ⟨fs, argsA, argsB, same, argsCount⟩ := publicArgs_trace wrapper_update_args (by decide +kernel) (by decide +kernel)
    (ordinaryInitResultPC a) (ordinaryInitResultPC b) codeA codeB (live a) (live b) stageStack
  have pc (c : Invocation base) : (updateSite c.view).pc = base + 56#64 :=
    stepPosition _ _ _ (argumentViews (initialized c.view)).1.1 (ordinaryInitResultPC c)
  obtain ⟨gs, callA, callB, callCount⟩ := publicCall_trace wrapper_calls.2.1 (by decide) (pc a) (pc b)
    (argsA.keepsCode codeA) (argsB.keepsCode codeB) (live a) (live b) same
  refine ⟨_, (initA.append argsA).append callA, (initB.append argsB).append callB, ?_⟩
  simp only [List.length_append, argsCount, callCount]
  have : wrapperUpdateArgs.length ≤ 4 := by decide +kernel
  omega

end Crypto.SHA512Blocks.ARM64.Caller
