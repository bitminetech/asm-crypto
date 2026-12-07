import Proofs.Ed25519PublicKey.ARM64ReboundEncoderFinish
import Proofs.Ed25519PublicKey.ARM64EncoderCoordinates

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (address_delta)
open Crypto.Ed25519.PublicKey (encode)
open Crypto.Reference.SHA512Block (Word)

private theorem encoderInputOffset (root : Word) : root - 224#64 = root - 288#64 + 64#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem encoderFrameGap (sp : Word) (i : Fin 128) :
    96 ≤ (sp + 64#64 + BitVec.ofNat 64 i.val - (sp - 96#64)).toNat := by
  have p : sp + 64#64 + BitVec.ofNat 64 i.val =
      sp - 96#64 + (160#64 + BitVec.ofNat 64 i.val) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-96#64) 160#64]
    rfl
  rw [p, address_delta]
  exact (show ∀ j : Fin 128, 96 ≤ (160#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem reboundEncoderBindings {base : Word} {s multiplied : Arm64.State}
    (entry : RootEncodeStart base s multiplied)
    (power : RootPowerEntry base s multiplied) (finished : RootPowerFinish base s multiplied)
    (encoder : RootEncoderFinish base s multiplied) :
    EncoderPowerBindings (base + 3792#64) (rootEncodeEntry multiplied) := by
  let enc := rootEncodeEntry multiplied
  let ep := encPowerEntry enc
  let powered := encPowered (base + 3792#64) enc
  have args := encPowerEntry_arguments enc power.encoderFrame
  have pointAtStack : enc.readReg64 .x1 = enc.sp + 64#64 :=
    entry.source.trans ((encoderInputOffset s.sp).trans (congrArg (· + 64#64) entry.stack.symm))
  have before (j : Fin 128) : 96 ≤ (enc.readReg64 .x1 + BitVec.ofNat 64 j.val - (enc.sp - 96#64)).toNat :=
    Eq.mpr (congrArg (fun p : Word => 96 ≤ (p + BitVec.ofNat 64 j.val - (enc.sp - 96#64)).toNat) pointAtStack)
      (encoderFrameGap enc.sp j)
  have z : fieldAt ep (ep.readReg64 .x0) = (encodingPoint enc).z :=
    encPowerEntry_z enc power.encoderFrame (fun j => by
      have gap := before (⟨64 + j.val, by have := j.isLt; omega⟩ : Fin 128)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at gap
      exact gap)
  have wherePoint : enc.readReg64 .x1 = ep.sp + 256#64 := by
    rw [entry.source, power.entryStack, show 480#64 = 224#64 + 256#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have epIndex : ep.readReg64 .x1 = base + 3792#64 + 2072#64 :=
    power.exponent.trans (BitVec.add_assoc base 3792#64 2072#64).symm
  exact ⟨finished.reference, z, epIndex, finished.abi.stack,
    finished.abi.stack.trans (encoderPowerEntry_stack enc power.encoderFrame),
    (finished.abi.registers 2).trans args.2.2.2.1,
    (finished.abi.registers 3).trans args.2.2.2.2.1,
    args.1.trans finished.abi.stack.symm,
    wherePoint.trans (congrArg (· + 256#64) finished.abi.stack.symm),
    power_keepsEncoderPoint encoder.place power.encoderFrame power.seedFrame finished.reference
      finished.abi power.seed wherePoint before,
    power_keepsEncoderAbove encoder.place power.encoderFrame power.seedFrame finished.reference finished.abi power.seed⟩

set_option maxRecDepth 8192 in
theorem reboundEncoder_reference {base : Word} {s multiplied : Arm64.State}
    (entry : RootEncodeStart base s multiplied) (power : RootPowerEntry base s multiplied)
    (finish : RootPowerFinish base s multiplied) (encoder : RootEncoderFinish base s multiplied) :
    let enc := rootEncodeEntry multiplied
    fieldAt (encodeReturned (base + 3792#64) enc) (enc.readReg64 .x0) = encode (encodingPoint enc).point := by
  have binding := reboundEncoderBindings entry power finish encoder
  have f := encoder_fieldsFromPower encoder.place binding
  exact encodeReturned_reference encoder.place
    ⟨⟨f.x, f.y, f.inverseX, f.inverseY, f.rawX, f.rawY, f.savedX, f.savedY, f.target,
      encoder.restore.aligned, encoder.restore.read⟩, binding.power, binding.z⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
