import Proofs.Ed25519PublicKey.ARM64CallerEncoderPower
import Proofs.Ed25519PublicKey.ARM64EncoderArithmeticGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (Word)

structure EncoderRestoreAccess (s : Arm64.State) : Prop where
  aligned : (((s.sp + 96#64) &&& 15#64 == 0#64) = true)
  read : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

attribute [local irreducible] publicKeyEncodeEntry encPowered encodeStored

set_option maxRecDepth 8192 in
private theorem encoderStored_stack {base s} (path : PointEncodePlacement base s) :
    (encodeStored base s).sp = (encPowered base s).sp := by
  have tail : (encodeStored base s).sp = (encCanonY base s).sp := by
    unfold encodeStored
    exact (encodeFinish_effect _ path.finish).stack
  exact tail.trans ((encCanonY_geometry path).stack.trans ((encCanonX_geometry path).stack.trans
    ((encY_geometry path).stack.trans (encX_geometry path).stack)))

private theorem encoderRestore_fromStack {root : Word} {stored : Arm64.State}
    (available : 1504 ≤ root.toNat) (rootAlign : root &&& 15#64 = 0#64)
    (stack : stored.sp = root - 480#64) (grants : PointStackGrants root stored) :
    EncoderRestoreAccess stored := by
  have save : stored.sp + 96#64 = root - 384#64 := by
    rw [stack, show 480#64 = 384#64 + 96#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [save]
    exact beq_iff_eq.mpr (subAligned root 384 (by omega) (by decide) rootAlign)
  · intro i
    rw [save, inStack root 384 1120 (by decide)]
    have grant := (grants (1120 + 8 * i.val) (by have := i.isLt; omega)).1
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at grant
    exact grant

private theorem encoderWorkSP (pointer root active : Word)
    (point : pointer = root - 224#64) (offset : pointer = active + 256#64) :
    active = root - 480#64 := by
  have known : pointer - 256#64 = active + 256#64 - 256#64 :=
    congrArg (fun p : Word => p - 256#64) offset
  rw [BitVec.add_sub_cancel, point, BitVec.sub_sub] at known
  exact known.symm

set_option maxRecDepth 8192 in
private theorem publicKeyEncoderStoredPath {windows base s} (path : PublicKeyPlacement windows base s) :
    LinkedPath s (encodeStored (base + 3760#64) (publicKeyEncodeEntry windows s)) := by
  have serial := publicKey_replays windows base s path
  exact serial.linkedEncodeEntry.trans (serial.encode.linkedStored path.encode)

private theorem callerStackRights {windows : Bool} {s : Arm64.State}
    (avail : 1504 ≤ s.sp.toNat)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true) : PointStackGrants s.sp s := by
  intro n fits
  have bound := publicKey_stackGrants windows s avail read stable write n 8 fits
  cases windows <;> exact bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_encoderRestoreGrants {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (multiplyStack : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp)
    (power : EncoderPowerBindings (base + 3760#64) (publicKeyEncodeEntry windows s)) :
    EncoderRestoreAccess (encodeStored (base + 3760#64) (publicKeyEncodeEntry windows s)) := by
  let enc := publicKeyEncodeEntry windows s
  let ep := base + 3760#64
  let stored := encodeStored ep enc
  have avail : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s avail read stable write i
  have rootAlign : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have mulSP := multiplyStack.trans (mulEntry_stack path aligned frameAligned (fun i => (grants i).2))
  have args := publicKeyEncode_arguments windows s
  have pointPtr : enc.readReg64 .x1 = s.sp - 224#64 := by
    rw [show enc.readReg64 .x1 = _ from args.2.1, mulSP,
      show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have postPowerSP : (encPowered ep enc).sp = s.sp - 480#64 :=
    encoderWorkSP (enc.readReg64 .x1) s.sp (encPowered ep enc).sp pointPtr power.pointOffset
  have endSP : stored.sp = s.sp - 480#64 := (encoderStored_stack path.encode).trans postPowerSP
  have before := callerStackRights avail read stable write
  have after : PointStackGrants s.sp stored := before.transport (publicKeyEncoderStoredPath path)
  exact encoderRestore_fromStack (root := s.sp) (stored := stored) avail rootAlign endSP after

end Crypto.Ed25519.PublicKey.ARM64
