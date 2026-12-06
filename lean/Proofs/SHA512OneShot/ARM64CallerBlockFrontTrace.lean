import Proofs.SHA512OneShot.ARM64CallerUpdateFrontTrace
import Proofs.SHA512OneShot.ARM64UpdateBlockTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents enter_code)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (wrapperUpdateEntry updateSaved updateFrontCode updateSetup_decodes SeedRoutine seedFrame_enter)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)

private def updateFrontEvents (pc sp ctx desc : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, desc + 8#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, desc + 16#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨false, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, [⟨true, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 32#64, pc + 112#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem updateFront_observed (s : Arm64.State) (length : Word) (ready : UpdateFrontGrants s length) :
    decodedEvents updateFrontCode s = updateFrontEvents s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨off, len, count, write, amount, empty⟩ := ready
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte]
    at off len count write amount empty
  have mask : Arm64.evalLogical .W64 .AND 0#64 127#64 Arm64.PState.zero = (0#64, none) := rfl
  simp (config := {decide := true}) [decodedEvents, updateFrontEvents, instructionObservation, dataAccesses,
    updateFrontCode, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execLogicalImm,
    Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    addWithCarry64_add, off, len, count, write, amount, empty, mask, BitVec.add_assoc]

theorem updateFront_tracePublic {s t : Arm64.State} {bytesS bytesT : Word} (a : UpdateFrontGrants s bytesS) (b : UpdateFrontGrants t bytesT)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x0 = t.readReg64 .x0) (descriptor : s.readReg64 .x1 = t.readReg64 .x1) :
    decodedEvents updateFrontCode s = decodedEvents updateFrontCode t := by
  rw [updateFront_observed s bytesS a, updateFront_observed t bytesT b, pc, sp, ctx, descriptor]


set_option maxRecDepth 8192 in
theorem callerBlockFront_trace {base : Word} (left right : Invocation base)
    (sp : left.view.sp = right.view.sp) (desc : left.view.readReg64 .x0 = right.view.readReg64 .x0) :
    ∃ events, LinkedReplay left.view events left.blockFront ∧
      LinkedReplay right.view events right.blockFront ∧ events.length ≤ 288 := by
  let s := left.view
  let t := right.view
  let a := wrapperUpdateEntry s
  let b := wrapperUpdateEntry t
  have sa := callerUpdateStage left
  have sb := callerUpdateStage right
  have pa := callerUpdateFront left
  have pb := callerUpdateFront right
  have fa := seedFrame_enter .update a pa.frame
  have fb := seedFrame_enter .update b pb.frame
  have va := updateFront_effect (updateSaved a) _ pa.ready
  have vb := updateFront_effect (updateSaved b) _ pb.ready
  obtain ⟨_, frontS, frontT, bound⟩ := callerUpdateFront_trace left right sp
  have stack : a.sp = b.sp := sa.stack.trans ((congrArg (fun p : Word => p - 304#64) sp).trans sb.stack.symm)
  have savedSP := fa.stack.trans ((congrArg (fun p : Word => p - 96#64 - SeedRoutine.update.locals) stack).trans fb.stack.symm)
  have savedSite (u : Arm64.State) (frame : Crypto.SHA512Block.ARM64.SeedFrameGrants u) :
      (updateSaved u).pc = u.pc + 28#64 :=
    congrArg Arm64.State.pc (enter_code u 96#64 frame.aligned frame.bottom frame.write)
  have textFit (pc : Word) : 160 + (SeedRoutine.update.image pc).code.length ≤ 2256 := by
    change 160 + (SeedRoutine.update.image 0#64).code.length ≤ 2256
    decide +kernel
  have ma := left.codeSlice (SeedRoutine.update.image (base + 160#64)) 160 rfl (textFit _) left.caller.image.update
  have mb := right.codeSlice (SeedRoutine.update.image (base + 160#64)) 160 rfl (textFit _) right.caller.image.update
  have pcA := (savedSite a pa.frame).trans (congrArg (fun p : Word => p + 28#64) sa.pc)
  have pcB := (savedSite b pb.frame).trans (congrArg (fun p : Word => p + 28#64) sb.pc)
  obtain ⟨_, descriptorS⟩ := fragment_replay updateSetup_decodes.1 pcA (frontS.keepsCode ma)
    (va.status.trans (fa.status.trans sa.running))
  obtain ⟨_, descriptorT⟩ := fragment_replay updateSetup_decodes.1 pcB (frontT.keepsCode mb)
    (vb.status.trans (fb.status.trans sb.running))
  have obs := updateFront_tracePublic pa.ready pb.ready (pcA.trans pcB.symm) savedSP
    (pa.context.trans ((congrArg (fun p : Word => p - 304#64) sp).trans pb.context.symm))
    (pa.descriptor.trans (desc.trans pb.descriptor.symm))
  have same := descriptorS.decoded_events.trans (obs.trans descriptorT.decoded_events.symm)
  have forms := localLinkedForms (checkStraightLine_permitted updateSetup_decodes.1)
  refine ⟨_, frontS.append (LinkedReplay.from descriptorS forms),
    frontT.append (same.symm ▸ LinkedReplay.from descriptorT forms), ?_⟩
  rw [List.length_append, descriptorS.event_count]
  have : updateFrontCode.length ≤ 32 := by decide +kernel
  omega

end Crypto.SHA512OneShot.ARM64
