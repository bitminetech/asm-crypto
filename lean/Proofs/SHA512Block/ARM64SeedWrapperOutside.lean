import Proofs.SHA512Block.ARM64SeedFinalOutside
import Proofs.SHA512Block.ARM64SeedUpdateOutside
import Proofs.SHA512Block.ARM64SeedWrapperDescriptor

namespace Crypto.SHA512Block.ARM64

open Crypto.Reference.SHA512Block (Word)

structure SeedWrapperOutside (s : Arm64.State) (p : Word) : Prop where
  wrapperSave : 96 ≤ (p - (s.sp - 96#64)).toNat
  init : 72 ≤ (p - (s.sp - 304#64)).toNat
  localSave : 96 ≤ (p - (s.sp - 304#64 - 96#64)).toNat
  block : 640 ≤ (p - (s.sp - 304#64 - 96#64 - 640#64)).toNat
  count : 8 ≤ (p - (s.sp - 304#64 + 64#64)).toNat
  pad : 128 ≤ (p - (s.sp - 304#64 + 72#64)).toNat
  output : 64 ≤ (p - s.readReg64 .x1).toNat

attribute [local irreducible] wrapperUpdateEntry wrapperFinalEntry wrapperReturned

set_option maxRecDepth 8192 in
theorem seedWrapper_keepsOutside {base s} (place : WrapperPlacement base s) (p : Word)
    (outside : SeedWrapperOutside s p) :
    (wrapperReturned s).mem.cells p = s.mem.cells p := by
  let up := wrapperUpdateEntry s
  let f := wrapperFinalEntry s
  have startFrame := wrapperPrefix_keepsOutside place p outside.wrapperSave outside.init
  have upSP : up.sp = s.sp - 304#64 := startFrame.1
  have upCtx : up.readReg64 .x0 = s.sp - 304#64 := (contextUpdate s).trans upSP
  have updateKept : (updateReturned up).mem.cells p = up.mem.cells p := by
    apply seedUpdate_keepsOutside up place.update p
    · rw [upSP]
      exact outside.localSave
    · rw [upCtx]
      exact outside.count
    · rw [upCtx]
      exact le_trans (by decide : 32 ≤ 128) outside.pad
  have final := contextFinal s
  have afterSP : (wrapperUpdated s).sp = s.sp - 304#64 := (updateRestores up place.update).1.trans upSP
  have finalSP : f.sp = s.sp - 304#64 := final.2.1.trans afterSP
  have finalCtx : f.readReg64 .x0 = s.sp - 304#64 := final.1.trans afterSP
  have finalKept : (seedFinalReturned f).mem.cells p = f.mem.cells p := by
    apply seedFinal_keepsOutside place.finalize p
    · rw [finalSP]
      exact outside.localSave
    · rw [finalSP]
      exact outside.block
    · rw [finalCtx]
      exact le_trans (by decide : 64 ≤ 72) outside.init
    · rw [finalCtx]
      exact outside.pad
    · rw [show f.readReg64 .x1 = _ from wrapperFinal_destination place]
      exact outside.output
  have finish : (wrapperReturned s).mem = (seedFinalReturned f).mem :=
    wrapperReturned_memory s place.finalFrame
  exact (congrArg (fun m : Arm64.Memory => m.cells p) finish).trans
    (finalKept.trans ((congrArg (fun m : Arm64.Memory => m.cells p) final.2.2).trans
      (updateKept.trans startFrame.2)))

end Crypto.SHA512Block.ARM64
