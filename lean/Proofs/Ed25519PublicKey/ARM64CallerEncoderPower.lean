import Proofs.Ed25519PublicKey.ARM64EncoderPowerBindingCore
import Proofs.Ed25519PublicKey.ARM64EncoderStack
import Proofs.Ed25519PublicKey.ARM64CallerPowerABI

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (Word)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_encoderPowerWithResources {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (multiplyStack : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp) :
    EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s) ∧
      EncoderPowerResources (base + 3792#64) (publicKeyEncodeEntry windows s) := by
  let enc := publicKeyEncodeEntry windows s
  let pow := encPowerEntry enc
  have avail : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s avail read stable write i
  have rootAlign : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have mulSP := multiplyStack.trans (mulEntry_stack path aligned frameAligned (fun i => (grants i).2))
  have args := publicKeyEncode_arguments windows s
  have stack : enc.sp = s.sp - 288#64 := args.2.2.1.trans mulSP
  have pointPtr : enc.readReg64 .x1 = s.sp - 224#64 := by
    rw [show enc.readReg64 .x1 = _ from args.2.1, mulSP,
      show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have before : PointStackGrants s.sp s := by
    intro n fits
    have bound := publicKey_stackGrants windows s avail read stable write n 8 fits
    cases windows <;> exact bound
  have serial := publicKey_replays windows base s path
  have encPath := serial.linkedEncodeEntry
  have frame := (snapshotFrame_fromStack 288 avail rootAlign (by decide) (by decide) stack
    (before.transport encPath)).1
  have powerSP : pow.sp = s.sp - 480#64 := by
    rw [show pow.sp = _ from encoderPowerEntry_stack enc frame, stack, BitVec.sub_sub]
    rfl
  have powerMemory := before.transport (encPath.trans serial.encode.linkedPowerEntry)
  have powerFrame := (snapshotFrame_fromStack 480 avail rootAlign (by decide) (by decide) powerSP powerMemory).1
  have powArgs := encPowerEntry_arguments enc frame
  have input : pow.readReg64 .x0 = s.sp - 160#64 := by
    rw [show pow.readReg64 .x0 = _ from powArgs.2.1, pointPtr,
      show 224#64 = 160#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have out : pow.readReg64 .x2 = s.sp - 480#64 := powArgs.1.trans powerSP
  have power := powerReturnMath_fromCallerStack path.encode.power powerFrame avail rootAlign powerSP input out powerMemory
  have abi := powerABI_fromCallerStack path.encode.power powerFrame power avail rootAlign powerSP input out powerMemory
  let powered := encPowered (base + 3792#64) enc
  have destination : powered.readReg64 .x19 = enc.readReg64 .x0 := by
    unfold powered encPowered
    exact (abi.registers ⟨2, by decide⟩).trans powArgs.2.2.2.1
  have pointer : powered.readReg64 .x20 = enc.readReg64 .x1 := by
    unfold powered encPowered
    exact (abi.registers ⟨3, by decide⟩).trans powArgs.2.2.2.2.1
  have powerStack : powered.sp = pow.sp := by
    unfold powered encPowered
    exact abi.stack
  have pos : enc.readReg64 .x1 = pow.sp + 256#64 := by
    rw [pointPtr, powerSP, show 480#64 = 224#64 + 256#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have seed := (powerSeed_fromCallerStack powerFrame avail rootAlign powerSP input powerMemory).1
  refine ⟨⟨power, ?_, ?_, powerStack, powerStack.trans (encoderPowerEntry_stack enc frame),
    destination, pointer, powArgs.1.trans powerStack.symm,
    pos.trans (congrArg (· + 256#64) powerStack.symm), ?_,
    power_keepsEncoderAbove path.encode frame powerFrame power abi seed⟩, ⟨frame, powerFrame, seed, abi.returns⟩⟩
  · apply encPowerEntry_z enc frame
    intro j
    have src : enc.readReg64 .x1 + 64#64 = s.sp - 160#64 := powArgs.2.1.symm.trans input
    rw [src, stack, BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl,
      inStack s.sp 160 1344 (by decide), inStack s.sp 384 1120 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
    have small : (BitVec.ofNat 64 (1344 + j.val)).toNat = 1344 + j.val :=
      Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [small]
    change 96 ≤ (2^64 - 1120 + (1344 + j.val)) % 2^64
    rw [show 2^64 - 1120 + (1344 + j.val) = 2^64 + (224 + j.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  · rw [show pow.readReg64 .x1 = _ from powArgs.2.2.1, show enc.pc = _ from path.encode.pc]
  · have before (j : Fin 128) : 96 ≤
        (enc.readReg64 .x1 + BitVec.ofNat 64 j.val - (enc.sp - 96#64)).toNat := by
      rw [pointPtr, stack, BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl,
        inStack s.sp 224 1280 (by decide), inStack s.sp 384 1120 (by decide), BitVec.add_assoc,
        ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
      have small : (BitVec.ofNat 64 (1280 + j.val)).toNat = 1280 + j.val :=
        Nat.mod_eq_of_lt (by have := j.isLt; omega)
      rw [small]
      change 96 ≤ (2^64 - 1120 + (1280 + j.val)) % 2^64
      rw [show 2^64 - 1120 + (1280 + j.val) = 2^64 + (160 + j.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    exact power_keepsEncoderPoint path.encode frame powerFrame power abi seed pos before

set_option maxRecDepth 8192 in
theorem publicKey_encoderPower {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (multiplyStack : (publicKeyMultiplied windows s).sp = (publicKeyMultiplyEntry windows s).sp) :
    EncoderPowerBindings (base + 3792#64) (publicKeyEncodeEntry windows s) :=
  (publicKey_encoderPowerWithResources path geometry aligned frameAligned read stable write multiplyStack).1

end Crypto.Ed25519.PublicKey.ARM64
