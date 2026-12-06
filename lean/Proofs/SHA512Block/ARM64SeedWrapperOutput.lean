import Proofs.SHA512Block.ARM64SeedWrapperReference

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Reference.SHA512Block (initial)

private theorem branchKeepsOutput (call : WrapperCall) (s : Arm64.State) :
    (wrapperCallee call s).readReg64 .x20 = s.readReg64 .x20 := by
  cases call <;> rfl

private theorem branchInputDestination (s : Arm64.State) :
    (wrapperCallee .finalize s).readReg64 .x1 = s.readReg64 .x1 := rfl

private theorem initArgs_output (s : Arm64.State) :
    (runDecoded wrapperInitArgs s).readReg64 .x20 = s.readReg64 .x1 := by
  simp (config := {decide := true}) [wrapperInitArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem finalArgs_output (s : Arm64.State) :
    (runDecoded wrapperFinalArgs s).readReg64 .x1 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [wrapperFinalArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

attribute [local irreducible] wrapperSaved wrapperInitialized wrapperUpdated wrapperFinalEntry

set_option maxRecDepth 8192 in
theorem wrapperFinal_destinationFromUpdate (s : Arm64.State) (place : SeedUpdatePlacement (wrapperUpdateEntry s)) :
    (wrapperFinalEntry s).readReg64 .x1 = s.readReg64 .x1 := by
  have original : (wrapperSaved s).readReg64 .x1 = s.readReg64 .x1 := by
    unfold wrapperSaved
    exact (decoded_register_frame (· == 1) SeedRoutine.wrapper.save s (by decide +kernel)).regs 1 (by decide)
  have called : (wrapperInitEntry s).readReg64 .x20 = s.readReg64 .x1 :=
    (branchKeepsOutput .init (wrapperInitSite s)).trans
      ((initArgs_output (wrapperSaved s)).trans original)
  have initialized : (wrapperInitialized s).readReg64 .x20 = s.readReg64 .x1 := by
    unfold wrapperInitialized
    exact ((Crypto.SHA512.ARM64.arm_frame (wrapperInitEntry s)).regs 20 (by decide : nativeSaved 20 = true)).trans called
  have prep : (wrapperUpdateSite s).readReg64 .x20 = s.readReg64 .x1 :=
    ((decoded_register_frame (· == 20) wrapperUpdateArgs (wrapperInitialized s) (by decide +kernel)).regs 20 (by decide)).trans initialized
  have passed : (wrapperUpdateEntry s).readReg64 .x20 = s.readReg64 .x1 :=
    (branchKeepsOutput .update (wrapperUpdateSite s)).trans prep
  have updated : (wrapperUpdated s).readReg64 .x20 = s.readReg64 .x1 := by
    unfold wrapperUpdated updateReturned
    exact ((seedFrame_leave .update (wrapperUpdateEntry s) (updateReturning (wrapperUpdateEntry s))
      place.epilogue).registers ⟨3, by decide⟩).trans passed
  unfold wrapperFinalEntry
  exact (branchInputDestination (wrapperFinalSite s)).trans
    ((finalArgs_output (wrapperUpdated s)).trans updated)

theorem wrapperFinal_destination {base s} (path : WrapperPlacement base s) :
    (wrapperFinalEntry s).readReg64 .x1 = s.readReg64 .x1 :=
  wrapperFinal_destinationFromUpdate s path.update

structure SeedWrapperContent (s : Arm64.State) (seed : Vector UInt8 32) : Prop where
  buffered : ∀ i : Fin 32, (wrapperPadStart s).mem.read8
    ((wrapperPadStart s).readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  iv : inputHash (finalBlockEntry (wrapperPadStart s)) = initial

theorem seedWrapperData_fromContent {base s seed} (path : WrapperPlacement base s)
    (content : SeedWrapperContent s seed) : SeedWrapperData s seed :=
  ⟨content.buffered, content.iv, wrapperFinal_destination path⟩

end Crypto.SHA512Block.ARM64
