import Proofs.SHA512OneShot.ARM64CallerUpdateReturn
import Proofs.SHA512OneShot.ARM64FinalizeBody

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.SHA512Block.ARM64
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Ed25519.PublicKey.ARM64 (subAligned)

private theorem updateKeepsOutput {base : Word} (call : Invocation base) :
    (wrapperUpdateEntry call.view).readReg64 .x20 = call.view.readReg64 .x1 := by
  let s := call.view
  have stage := callerInitStages call
  have frame := seedFrame_enter .wrapper s stage.frame
  have copied (t : Arm64.State) :
      (wrapperCallee .init (runDecoded wrapperInitArgs t)).readReg64 .x20 = t.readReg64 .x1 := by
    simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperInitArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have held := (Crypto.SHA512.ARM64.arm_frame (wrapperInitEntry s)).regs 20 (by decide)
  have args (t : Arm64.State) :
      (wrapperCallee .update (runDecoded wrapperUpdateArgs t)).readReg64 .x20 = t.readReg64 .x20 := by
    simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperUpdateArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact (args (wrapperInitialized s)).trans (held.trans ((copied (wrapperSaved s)).trans frame.second))

private theorem updateLink {base : Word} (call : Invocation base) :
    (wrapperUpdateEntry call.view).readReg64 .lr = base + 60#64 := by
  have affine (t : Arm64.State) : (wrapperCallee .update t).readReg64 .lr = (wrapperCallee .update t).pc - 100#64 := by
    change t.pc + 4#64 = t.pc + 104#64 - 100#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have shape : (wrapperUpdateEntry call.view).readReg64 .lr = (wrapperUpdateEntry call.view).pc - 100#64 :=
    affine (wrapperUpdateSite call.view)
  rw [shape, (callerUpdateStage call).pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def callerFinalSite (s : Arm64.State) (m : ByteList) := runDecoded wrapperFinalArgs (callerUpdated s m)
def callerFinalizeEntry (s : Arm64.State) (m : ByteList) := wrapperCallee .finalize (callerFinalSite s m)
def callerFinalizeStarted (s : Arm64.State) (m : ByteList) := finalStarted (callerFinalizeEntry s m)

structure FinalSite (base : Word) (s : Arm64.State) (m : ByteList) : Prop where
  entryPC : (callerFinalizeEntry s m).pc = base + 384#64
  entryStack : (callerFinalizeEntry s m).sp = s.sp - 304#64
  entryLive : (callerFinalizeEntry s m).status = .Running
  entryLink : (callerFinalizeEntry s m).readReg64 .lr = base + 72#64
  entryMemory : (callerFinalizeEntry s m).mem = (callerUpdateBody s m).mem
  frame : SeedFrameGrants (callerFinalizeEntry s m)
  pc : (callerFinalizeStarted s m).pc = base + 424#64
  stack : (callerFinalizeStarted s m).sp = s.sp - 400#64
  context : (callerFinalizeStarted s m).readReg64 .x19 = s.sp - 304#64
  destination : (callerFinalizeStarted s m).readReg64 .x20 = s.readReg64 .x1
  buffer : (callerFinalizeStarted s m).readReg64 .x21 = s.sp - 304#64 + 72#64
  live : (callerFinalizeStarted s m).status = .Running

private theorem branchArguments (s : Arm64.State) :
    let t := wrapperCallee .finalize (runDecoded wrapperFinalArgs s)
    t.pc = s.pc + 324#64 ∧ t.sp = s.sp ∧ t.readReg64 .lr = s.pc + 12#64 ∧
      t.readReg64 .x0 = s.sp ∧ t.readReg64 .x1 = s.readReg64 .x20 ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperFinalArgs, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerFinalizeSite {base : Word} (call : Invocation base) : FinalSite base call.view call.message := by
  let s := call.view
  let m := call.message
  let up := callerUpdated s m
  let entry := callerFinalizeEntry s m
  let started := callerFinalizeStarted s m
  let blocks := messageBlocks m.bytes.data
  let f := call.blockFront
  let next := updateTailEntry blocks f
  let tail := (f.readReg64 .x21).toNat % 128
  have prior := callerUpdateReturn call
  have update := callerUpdateStage call
  have front := callerUpdateFront call
  have body := updateFront_effect _ _ front.ready
  obtain ⟨_, path⟩ := front.path
  have copied := copyPrefix_effect next tail (updateCopyGrants f blocks (callerUpdateData call)) tail (by omega)
  have test := seedCopyTest_effect (copyPrefix next tail)
  have tailMem : (callerUpdateBody s m).mem = (copyPrefix next tail).mem := test.memory
  have args := branchArguments up
  have sp : entry.sp = s.sp - 304#64 := args.2.1.trans (prior.stack.trans update.stack)
  have callPC : up.pc = base + 60#64 := prior.returns.trans (updateLink call)
  have pc : entry.pc = base + 384#64 := by
    rw [show entry.pc = _ from args.1, callPC, BitVec.add_assoc]; rfl
  have link : entry.readReg64 .lr = base + 72#64 := by
    rw [show entry.readReg64 .lr = _ from args.2.2.1, callPC, BitVec.add_assoc]; rfl
  have mem : entry.mem = (callerUpdateBody s m).mem := args.2.2.2.2.2.1.trans prior.memory
  have active : entry.status = .Running := args.2.2.2.2.2.2.trans (prior.status.trans update.running)
  have output : up.readReg64 .x20 = s.readReg64 .x1 :=
    (prior.registers ⟨3, by decide⟩).trans (updateKeepsOutput call)
  have alignment : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.caller.stackAligned
  have room : 1040 ≤ s.sp.toNat := call.caller.stackSpace
  have bottom : entry.sp - 96#64 = call.memory.frame.base + 640#64 := by
    rw [sp, BitVec.sub_sub]
    change s.sp - 400#64 = s.sp - 1040#64 + 640#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have frame : SeedFrameGrants entry := by
    refine ⟨?_, ?_, ?_⟩
    · change (entry.sp &&& 15#64 == 0#64) = true
      rw [sp]
      exact beq_iff_eq.mpr (subAligned s.sp 304 (by omega) (by decide) alignment)
    · rw [sp, BitVec.sub_sub]
      exact subAligned s.sp 400 (by omega) (by decide) alignment
    · intro i
      rw [mem, tailMem, copied.write, bottom, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl,
        ← BitVec.ofNat_add]
      apply callerTail_keepsWritable call
      rw [show f.mem = _ from body.memory, Crypto.ARM64.Imported.canWrite_write64]
      exact path.keepsWritable _ _ (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) _ 8
        (by change 640 + 8 * i.val + 8 ≤ 1040; have := i.isLt; omega))
  have keep := finalStart_effect entry frame
  have opened := seedFrame_enter .finalize entry frame
  have nextArgs := finalArgs_effect (finalSaved entry)
  have openPC : (finalSaved entry).pc = entry.pc + 28#64 := by
    unfold finalSaved SeedRoutine.save
    rw [Crypto.HMACSHA256.ARM64.enter_code entry _ frame.aligned frame.bottom frame.write]
    rfl
  have ctx : entry.readReg64 .x0 = s.sp - 304#64 := args.2.2.2.1.trans (prior.stack.trans update.stack)
  have dst : entry.readReg64 .x1 = s.readReg64 .x1 := args.2.2.2.2.1.trans output
  refine ⟨pc, sp, active, link, mem, frame, ?_, ?_, keep.1.trans ctx, keep.2.1.trans dst,
    keep.2.2.trans (congrArg (· + 72#64) ctx), nextArgs.status.trans (opened.status.trans active)⟩
  · rw [show started.pc = _ from nextArgs.pc, openPC, pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · rw [show started.sp = _ from nextArgs.stack, show (finalSaved entry).sp = _ from opened.stack,
      sp, SeedRoutine.locals, BitVec.sub_zero, BitVec.sub_sub]; rfl

end Crypto.SHA512OneShot.ARM64
