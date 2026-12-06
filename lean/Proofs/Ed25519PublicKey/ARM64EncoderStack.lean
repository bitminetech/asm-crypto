import Proofs.Ed25519PublicKey.ARM64CallerMulABI
import Proofs.Ed25519PublicKey.ARM64PowerStack

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller leave_caller)

private theorem statusKeepsStack (s : Arm64.State) : (runDecoded publicKeyStatusCode s).sp = s.sp := rfl

theorem encoderPowerEntry_stack (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (encPowerEntry s).sp = s.sp - 192#64 := by
  have afterSave (t : Arm64.State) : (encodeCallEntry 52 976#64 encodePowerArgs t).sp = t.sp := rfl
  have link : (encPowerEntry s).sp = (encSaved s).sp := afterSave _
  rw [link, encSaved, encodeSave, enter_caller s 96#12 frame.aligned frame.frameAligned frame.write]
  change s.sp - 96#64 - 96#64 = _
  rw [BitVec.sub_sub]
  rfl

private theorem encoderXEntry_stack (base) (s : Arm64.State) :
    (encXEntry base s).sp = (encPowered base s).sp := by
  have args (t : Arm64.State) : (encodeCallEntry 68 1280#64 encodeXArgs t).sp = t.sp := rfl
  exact args _

private theorem encoderYEntry_stack (base) (s : Arm64.State) :
    (encYEntry base s).sp = (encX base s).sp := by
  have args (t : Arm64.State) : (encodeCallEntry 84 1280#64 encodeYArgs t).sp = t.sp := rfl
  exact args _

private theorem freezeXEntry_stack (base) (s : Arm64.State) :
    (encFreezeXEntry base s).sp = (encY base s).sp := by
  have args (t : Arm64.State) : (encodeCallEntry 96 1152#64 (encodeFreezeArgs 32#12) t).sp = t.sp := rfl
  exact args _

private theorem freezeYEntry_stack (base) (s : Arm64.State) :
    (encFreezeYEntry base s).sp = (encCanonX base s).sp := by
  have args (t : Arm64.State) : (encodeCallEntry 108 1152#64 (encodeFreezeArgs 64#12) t).sp = t.sp := rfl
  exact args _

private theorem encoderRestore_stack (s : Arm64.State)
    (aligned : ((s.sp + 96#64) &&& 15#64 == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded encodeRestore s).sp = s.sp + 96#64 + 96#64 := by
  unfold encodeRestore
  rw [leave_caller _ 96#12 aligned reads]
  rfl

attribute [local irreducible] encPowerEntry encPowered encXEntry encYEntry encX encY
  encFreezeXEntry encFreezeYEntry encCanonX encCanonY encodeStored encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encodeReturned_stack {base s} (path : PointEncodePlacement base s)
    (input : EncodeReferencePlacement base s) (frame : SnapshotFrameGrant s)
    (powerFrame : SnapshotFrameGrant (encPowerEntry s)) : (encodeReturned base s).sp = s.sp := by
  have powered : (encPowered base s).sp = (encPowerEntry s).sp := by
    unfold encPowered
    exact powerReturned_stack path.power input.power powerFrame
  have x : (encX base s).sp = (encXEntry base s).sp := by
    unfold encX
    exact (field_result .mul _ path.xMul).stack
  have y : (encY base s).sp = (encYEntry base s).sp := by
    unfold encY
    exact (field_result .mul _ path.yMul).stack
  have frozenX : (encCanonX base s).sp = (encFreezeXEntry base s).sp := by
    unfold encCanonX freezeOps
    exact (Crypto.Ed25519.Freeze.ARM64.serial _ path.freezeXAccess).2.2.1
  have frozenY : (encCanonY base s).sp = (encFreezeYEntry base s).sp := by
    unfold encCanonY freezeOps
    exact (Crypto.Ed25519.Freeze.ARM64.serial _ path.freezeYAccess).2.2.1
  have stored : (encodeStored base s).sp = s.sp - 192#64 := by
    calc
      (encodeStored base s).sp = (encCanonY base s).sp := by
        unfold encodeStored
        exact (encodeFinish_effect _ path.finish).stack
      _ = (encFreezeYEntry base s).sp := frozenY
      _ = (encCanonX base s).sp := freezeYEntry_stack base s
      _ = (encFreezeXEntry base s).sp := frozenX
      _ = (encY base s).sp := freezeXEntry_stack base s
      _ = (encYEntry base s).sp := y
      _ = (encX base s).sp := encoderYEntry_stack base s
      _ = (encXEntry base s).sp := x
      _ = (encPowered base s).sp := encoderXEntry_stack base s
      _ = (encPowerEntry s).sp := powered
      _ = s.sp - 192#64 := encoderPowerEntry_stack s frame
  have restored : (encodeReturned base s).sp = (encodeStored base s).sp + 96#64 + 96#64 := by
    unfold encodeReturned
    exact encoderRestore_stack _ input.aligned input.readable
  rw [restored, stored, BitVec.add_assoc, show 96#64 + 96#64 = 192#64 from rfl, BitVec.sub_add_cancel]

attribute [local irreducible] publicKeyReadyReturn publicKeySaved publicKeyMultiplyEntry
  publicKeyMultiplied publicKeyEncodeEntry publicKeyEncoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_readyReturnStack {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (multiplyStack : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp)
    (encoder : EncodeReferencePlacement (base + 3760#64) (publicKeyEncodeEntry windows s)) :
    (publicKeyReadyReturn windows base s).sp = (publicKeySaved s).sp := by
  have avail : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s avail read stable write i
  have rootAlign : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have stack : (publicKeyEncodeEntry windows s).sp = s.sp - 288#64 :=
    (publicKeyEncode_arguments windows s).2.2.1.trans (multiplyStack.trans
      (mulEntry_stack path aligned frameAligned (fun i => (grants i).2)))
  have before : PointStackGrants s.sp s := by
    intro n fits
    have bound := publicKey_stackGrants windows s avail read stable write n 8 fits
    cases windows <;> exact bound
  have serial := publicKey_replays windows base s path
  have entryPath := serial.linkedEncodeEntry
  have frame := (snapshotFrame_fromStack 288 avail rootAlign (by decide) (by decide) stack
    (before.transport entryPath)).1
  have powerSP : (encPowerEntry (publicKeyEncodeEntry windows s)).sp = s.sp - 480#64 := by
    rw [encoderPowerEntry_stack _ frame, stack, BitVec.sub_sub]
    rfl
  have power := (snapshotFrame_fromStack 480 avail rootAlign (by decide) (by decide) powerSP
    (before.transport (entryPath.trans serial.encode.linkedPowerEntry))).1
  have encoded : (publicKeyEncoded windows base s).sp = (publicKeyEncodeEntry windows s).sp := by
    unfold publicKeyEncoded
    exact encodeReturned_stack path.encode encoder frame power
  have statusSP : (publicKeyReadyReturn windows base s).sp = (publicKeyEncoded windows base s).sp := by
    unfold publicKeyReadyReturn
    exact statusKeepsStack _
  exact statusSP.trans (encoded.trans (stack.trans
    (publicKeySaved_effect s aligned frameAligned (fun i => (grants i).2)).1.symm))

end Crypto.Ed25519.PublicKey.ARM64
