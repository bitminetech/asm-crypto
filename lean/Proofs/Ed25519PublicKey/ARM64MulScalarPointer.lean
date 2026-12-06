import Proofs.Ed25519PublicKey.ARM64MulCounter

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub)

theorem doubleCall_keepsScalar (s : Arm64.State) :
    (mulDoubleEntry s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [mulDoubleEntry, mulDoubleSite, mulDoubleArgs, linkedBranch,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem addCall_keepsScalar (s : Arm64.State) :
    (linkedBranch (runDecoded mulAddArgs s) (448#64 - 232#64)).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [mulAddArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem doubledScalar {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulDoubled s).readReg64 .x20 = s.readReg64 .x20 := by
  have target : (mulDoubleEntry s).readReg64 .x0 = (mulDoubleEntry s).sp + parentResultOffset .doubling := by
    obtain ⟨arg, sp⟩ := mulDoubleEntry_geometry s
    rw [arg, sp, parentResultOffset, BitVec.add_zero]
  have restored := pointReturned_registers place.double data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible) target data.doubleReturn ⟨3, by decide⟩
  exact restored.trans (doubleCall_keepsScalar s)

attribute [local irreducible] mulDoubled

set_option maxRecDepth 8192 in
theorem mulAdded_keepsScalar {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulAdded s).readReg64 .x20 = s.readReg64 .x20 := by
  have target : (mulAddEntry s).readReg64 .x0 = (mulAddEntry s).sp + parentResultOffset .addition := by
    obtain ⟨arg, sp⟩ := mulAddEntry_geometry s
    rw [arg, sp]
    rfl
  have restored := pointReturned_registers place.add data.addFrame data.addCopyLeft
    (fun _ => data.addCopyRight) target data.addReturn ⟨3, by decide⟩
  have passed : (mulAddEntry s).readReg64 .x20 = (mulDoubled s).readReg64 .x20 :=
    addCall_keepsScalar (mulDoubled s)
  exact restored.trans (passed.trans (doubledScalar place data))

private theorem maskTail_keepsScalar (s : Arm64.State) :
    (runDecoded maskTailCode s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [maskTailCode, mulMaskCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.execMoveWide, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_sub]

private theorem shifted_keepsScalar (s : Arm64.State) :
    (maskShifted s).readReg64 .x20 = (maskLoaded s).readReg64 .x20 := by
  unfold maskShifted
  rw [scalarShift_effect]
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem maskKeepsScalar (s : Arm64.State) (grant : s.mem.canRead (scalarAddress s) 1 = true) :
    (maskReady s).readReg64 .x20 = s.readReg64 .x20 :=
  (maskTail_keepsScalar (maskShifted s)).trans
    ((shifted_keepsScalar s).trans (maskLoaded_effect s grant).regs.1)

attribute [local irreducible] mulAdded

set_option maxRecDepth 8192 in
theorem mulRound_keepsScalar {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (i : Fin 256) (index : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 i.val) :
    (mulRound s).readReg64 .x20 = s.readReg64 .x20 := by
  have mask := mulMask_effect (mulAdded s) place.scalar
  have selected := selectPrefix_effect (mulMasked s) (scalarSelected (mulAdded s)) place.select 16 (by decide)
  have atEnd : (mulSelected s).readReg64 .x21 = BitVec.ofNat 64 i.val :=
    selected.index.trans (mask.index.trans index)
  have latch := mulLatch_effect (mulSelected s) i atEnd
  exact latch.scalar.trans (selected.scalar.trans ((maskKeepsScalar (mulAdded s) place.scalar).trans
    (mulAdded_keepsScalar place data)))

private theorem prefix_step (s : Arm64.State) (n : Nat) :
    mulPrefix s (n + 1) = mulRound (mulPrefix s n) := rfl

attribute [local irreducible] mulPrefix mulRound

set_option maxRecDepth 8192 in
theorem mulPrefix_keepsScalar {base s} (place : PointMulPlacement base s)
    (data : ∀ i < 256, MulRoundResources (mulPrefix s i)) (n : Nat) (bound : n ≤ 256) :
    (mulPrefix s n).readReg64 .x20 = (mulEntered s).readReg64 .x20 := by
  induction n with
  | zero => unfold mulPrefix; rfl
  | succ n ih =>
    have fits : n < 256 := by omega
    have count := mulPrefix_counter place data n fits
    have after := mulRound_keepsScalar (place.round ⟨n, fits⟩) (data n fits) ⟨255 - n, by omega⟩ count
    rw [prefix_step]
    exact after.trans (ih (by omega))

end Crypto.Ed25519.PublicKey.ARM64
