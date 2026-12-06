import Proofs.Ed25519PublicKey.ARM64MulCounter
import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

private theorem doubleCall_keepsDestination (s : Arm64.State) :
    (mulDoubleEntry s).readReg64 .x19 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [mulDoubleEntry, mulDoubleSite, mulDoubleArgs, linkedBranch,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem addCall_keepsDestination (s : Arm64.State) :
    (linkedBranch (runDecoded mulAddArgs s) (448#64 - 232#64)).readReg64 .x19 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [mulAddArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem doubledDestination {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulDoubled s).readReg64 .x19 = s.readReg64 .x19 := by
  have target : (mulDoubleEntry s).readReg64 .x0 = (mulDoubleEntry s).sp + parentResultOffset .doubling := by
    obtain ⟨arg, sp⟩ := mulDoubleEntry_geometry s
    rw [arg, sp, parentResultOffset, BitVec.add_zero]
  have restored := pointReturned_registers place.double data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible) target data.doubleReturn ⟨2, by decide⟩
  exact restored.trans (doubleCall_keepsDestination s)

attribute [local irreducible] mulDoubled

set_option maxRecDepth 8192 in
private theorem addedDestination {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulAdded s).readReg64 .x19 = s.readReg64 .x19 := by
  have target : (mulAddEntry s).readReg64 .x0 = (mulAddEntry s).sp + parentResultOffset .addition := by
    obtain ⟨arg, sp⟩ := mulAddEntry_geometry s
    rw [arg, sp]
    rfl
  have restored := pointReturned_registers place.add data.addFrame data.addCopyLeft
    (fun _ => data.addCopyRight) target data.addReturn ⟨2, by decide⟩
  have passed : (mulAddEntry s).readReg64 .x19 = (mulDoubled s).readReg64 .x19 :=
    addCall_keepsDestination (mulDoubled s)
  exact restored.trans (passed.trans (doubledDestination place data))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem maskDestination (s : Arm64.State) (grant : s.mem.canRead (scalarAddress s) 1 = true) :
    (maskReady s).readReg64 .x19 = s.readReg64 .x19 := by
  rw [← armMask_shape]
  simp (config := {decide := true}) [scalarAddress, Arm64.State.readReg64, Arm64.RegFile.read] at grant
  simp (config := {decide := true}) [mulMaskCode, runDecoded, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.evalBitfield, Arm64.execLdr, Arm64.execLogicalImm, Arm64.execDataProc2, Arm64.execAddSubShift,
    Arm64.execMoveWide, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, grant]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem selectWordDestination (s : Arm64.State) (i : Fin 16) (ready : SelectGrant s)
    (cursor : s.readReg64 .x10 = Crypto.SHA512Block.RISCV64.wordOffset i.val) :
    (selectWord s).readReg64 .x19 = s.readReg64 .x19 := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold Arm64.State.spAligned at aligned
  have idx : s.regs.regs 10#5 = Crypto.SHA512Block.RISCV64.wordOffset i.val := cursor
  simp (config := {decide := true}) [selectAddress, selectOther, Arm64.State.readReg64, Arm64.RegFile.read,
    idx] at left right write
  simp (config := {decide := true}) [selectWord, mulSelectWord, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.extendVal,
    Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.setPState,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, aligned, left, right, write, idx]
  split <;> rfl

set_option maxRecDepth 8192 in
private theorem selectDestination (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit)
    (n : Nat) (fits : n ≤ 16) : (selectPrefix s n).readReg64 .x19 = s.readReg64 .x19 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 16 := ⟨n, by omega⟩
    have prev := selectPrefix_effect s bit ready n (by omega)
    have grant : SelectGrant mid := by
      constructor
      · unfold Arm64.State.spAligned
        rw [prev.stack]
        exact ready.aligned
      · rw [selectAddress, prev.stack, prev.cursor, prev.memory]
        exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (ready.readable i)
      · rw [selectOther, prev.stack, prev.cursor, prev.memory]
        exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (ready.right i)
      · rw [selectAddress, prev.stack, prev.cursor, prev.memory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
        exact ready.write i
    rw [selectPrefix]
    exact (selectWordDestination mid i grant prev.cursor).trans (ih (by omega))

attribute [local irreducible] mulAdded mulPrefix mulRound mulEntered

set_option maxRecDepth 8192 in
theorem mulRound_keepsDestination {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (counter : Fin 256) (index : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 counter.val) :
    (mulRound s).readReg64 .x19 = s.readReg64 .x19 := by
  let bit := scalarSelected (mulAdded s)
  have mask := mulMask_effect (mulAdded s) place.scalar
  have selected := selectPrefix_effect (mulMasked s) bit place.select 16 (by decide)
  have nextIndex := selected.index.trans (mask.index.trans index)
  have latch := mulLatch_effect (mulSelected s) counter nextIndex
  unfold mulRound
  exact latch.result.trans ((selectDestination (mulMasked s) bit place.select 16 (by decide)).trans
    ((maskDestination (mulAdded s) place.scalar).trans (addedDestination place data)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulPrefix_destination {base s} (place : PointMulPlacement base s)
    (resources : ∀ i < 256, MulRoundResources (mulPrefix s i))
    (frame : SnapshotFrameGrant s) (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256)
    (grants : MulNeutralGrant s) (n : Nat) (fits : n ≤ 256) :
    (mulPrefix s n).readReg64 .x19 = s.readReg64 .x0 := by
  induction n with
  | zero =>
    rw [mulPrefix]
    exact (mulEntered_geometry s frame baseCopy grants).2.1
  | succ n ih =>
    let round : Fin 256 := ⟨n, by omega⟩
    have step := mulRound_keepsDestination (place.round round) (resources n round.isLt)
      ⟨255 - n, by omega⟩ (mulPrefix_counter place resources n round.isLt)
    rw [mulPrefix]
    exact step.trans (ih (by omega))

end Crypto.Ed25519.PublicKey.ARM64
