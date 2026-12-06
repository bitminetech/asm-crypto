import Proofs.SHA512OneShot.ARM64CallerDigest

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (firstPadBlock)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.SHA512Block.ARM64 (runOneBlock_result OneBlockInput oneBlockReturn hashAddress seedCall_effect digestInitialize seedCallCode emitDigest_effect)

structure DigestFrameAt (s t : Arm64.State) (p : Word) : Prop where
  cell : t.mem.cells p = s.mem.cells p

private theorem digestStartView (s : Arm64.State) :
    (runDecoded digestInitialize s).mem = s.mem ∧
      (runDecoded digestInitialize s).status = s.status ∧
      (runDecoded digestInitialize s).readReg64 .x20 = s.readReg64 .x20 := ⟨rfl, rfl, rfl⟩

private theorem digestStartFrame (s : Arm64.State) (p : Word) (inv : OneBlockInput (enterLastBlock s))
    (stack hash : Word) (sp : (enterLastBlock s).sp = stack) (context : (enterLastBlock s).readReg64 .x0 = hash)
    (work : 640 ≤ (p - (stack - 640#64)).toNat) (outside : 64 ≤ (p - hash).toNat) :
    (digestStart s).mem.cells p = (enterLastBlock s).mem.cells p := by
  rw [show (digestStart s).mem = _ from (digestStartView (returnLastBlock s)).1]
  apply (runOneBlock_result (enterLastBlock s) inv).outside
  · rw [sp]
    exact work
  · rw [hashAddress, context]
    exact outside

private theorem digestOutput (s : Arm64.State) (inv : OneBlockInput (enterLastBlock s)) :
    (digestStart s).readReg64 .x20 = (writeLength s).readReg64 .x20 := by
  have same : (enterLastBlock s).readReg64 .x20 = (writeLength s).readReg64 .x20 := rfl
  have run := runOneBlock_result (enterLastBlock s) inv
  exact (digestStartView (returnLastBlock s)).2.2.trans ((run.kept.regs 20 (by decide)).trans same)

attribute [local irreducible] digestStart enterLastBlock in
set_option maxRecDepth 8192 in
theorem callerDigest_frame {base : Word} (call : Invocation base) (p : Word)
    (work : 640 ≤ (p - call.memory.frame.base).toNat)
    (hash : 64 ≤ (p - (call.view.sp - 304#64)).toNat)
    (buffer : 128 ≤ (p - (call.view.sp - 304#64 + 72#64)).toNat)
    (digest : 64 ≤ (p - call.view.readReg64 .x1).toNat) :
    DigestFrameAt (callerFinalizeStarted call.view call.message) call.digestDone p := by
  let start := callerFinalizeStarted call.view call.message
  let pad := call.padded
  let stage := call.preparedLength
  let entered := enterLastBlock stage
  let writing := digestStart stage
  let count := BitVec.ofNat 64 call.message.bytes.size
  let bufferAddr := call.view.sp - 304#64 + 72#64
  have positions := callerFinalizeSite call
  have marker := padBlock_result start count (callerPadInput call)
  have prepared := callerPreparedLength_site call
  have optional := prepareLength_result pad count (firstPadBlock call.message.bytes.data) (callerPrepareLength call)
  have padSP : pad.sp - 640#64 = call.memory.frame.base := by
    rw [show pad.sp = _ from marker.stack, positions.stack, BitVec.sub_sub]
    rfl
  have padFrame : pad.mem.cells p = start.mem.cells p := marker.outside p (by rw [positions.buffer]; exact buffer)
  have optionalFrame : stage.mem.cells p = pad.mem.cells p := optional.outside p
    (fun _ => by rw [padSP]; exact work)
    (by rw [show pad.readReg64 .x19 = _ from marker.context, positions.context]; exact hash)
    (by
      rw [show pad.readReg64 .x21 = _ from marker.buffer, positions.buffer]
      exact (show 112 ≤ 128 by decide).trans buffer)
  have lengthFrame : entered.mem.cells p = stage.mem.cells p := by
    rw [show entered.mem = _ from nativeLengthMemory call]
    apply encodedLength_outside
    rw [prepared.buffer]
    exact frameOffset p bufferAddr 112 128 16 (by decide) (by decide) buffer
  have one := callerLastSite call
  have coreInput := callerDigestInput call
  have stackFrame : 640 ≤ (p - ((call.view.sp - 400#64) - 640#64)).toNat := by
    rw [BitVec.sub_sub]
    exact work
  have setup : OneBlockInput entered := coreInput.compression
  have sp : entered.sp = call.view.sp - 400#64 := one.stack
  have ctx : entered.readReg64 .x0 = call.view.sp - 304#64 := one.hash
  have compressFrame := @digestStartFrame stage p setup (call.view.sp - 400#64) (call.view.sp - 304#64) sp ctx stackFrame hash
  have write := length_effect stage _ prepared.grants
  have atOutput : writing.readReg64 .x20 = call.view.readReg64 .x1 :=
    (digestOutput stage setup).trans (write.output.trans prepared.output)
  have store := emitDigest_effect writing coreInput.output 8 (by decide)
  have finalFrame : call.digestDone.mem.cells p = writing.mem.cells p := by
    rw [show call.digestDone.mem = _ from store.memory, atOutput]
    exact writeWords_outside _ _ _ 8 _ digest
  have beforeCompress := lengthFrame.trans (optionalFrame.trans padFrame)
  have afterCompress := compressFrame.trans beforeCompress
  exact ⟨Eq.trans finalFrame afterCompress⟩

set_option maxRecDepth 8192 in
theorem callerDigest_running {base : Word} (call : Invocation base) : call.digestDone.status = .Running := by
  obtain ⟨_, path⟩ := callerLastPath call
  have ready := callerDigestInput call
  have finish := emitDigest_effect (digestStart call.preparedLength) ready.output 8 (by decide)
  exact finish.status.trans ((digestStartView _).2.1.trans (linkedFinished path))

end Crypto.SHA512OneShot.ARM64
