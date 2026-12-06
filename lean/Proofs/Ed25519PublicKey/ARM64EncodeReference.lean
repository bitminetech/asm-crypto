import Proofs.Ed25519PublicKey.ARM64PowerResult
import Proofs.Ed25519PublicKey.ARM64EncodeReplay
import Proofs.Ed25519PublicKey.ARM64PointAddition

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (leave_caller)
open Crypto.Ed25519.PublicKey (EncodingCalls residue encode)
open Crypto.X25519.Add (Words FieldElement ofLE_words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Invert (ProductChain exponent)
open Crypto.Reference.SHA512Block (Word)

private theorem freezeResult (s : Arm64.State) (access : Crypto.Ed25519.Freeze.ARM64.Operands s) :
    (readWords (runDecoded freezeOps s).mem (s.readReg64 .x0)).value = residue (fieldAt s (s.readReg64 .x1)) := by
  obtain ⟨memory, _, _, _, canonical⟩ := Crypto.Ed25519.Freeze.ARM64.serial s access
  rw [show (runDecoded freezeOps s).mem = _ from memory, readStoredWords, ← ofLE_words]
  exact canonical

def encodingPoint (s : Arm64.State) := pointAt s (s.readReg64 .x1)
def encodingInverse (base : Word) (s : Arm64.State) :=
  fieldAt (encPowered base s) ((encPowerEntry s).readReg64 .x2)
def encodingXProduct (base : Word) (s : Arm64.State) :=
  fieldAt (encX base s) ((encXEntry base s).readReg64 .x0)
def encodingYProduct (base : Word) (s : Arm64.State) :=
  fieldAt (encY base s) ((encYEntry base s).readReg64 .x0)

attribute [local irreducible] runDecoded powerReturned encCanonX encCanonY

set_option maxHeartbeats 3500000 in
structure EncodeAfterPowerPlacement (base : Word) (s : Arm64.State) : Prop where
  x : fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x1) = (encodingPoint s).x
  y : fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x1) = (encodingPoint s).y
  inverseX : fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x2) = encodingInverse base s
  inverseY : fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x2) = encodingInverse base s
  rawX : fieldAt (encFreezeXEntry base s) ((encFreezeXEntry base s).readReg64 .x1) = encodingXProduct base s
  rawY : fieldAt (encFreezeYEntry base s) ((encFreezeYEntry base s).readReg64 .x1) = encodingYProduct base s
  savedX : encodeXLimb (encCanonY base s) = readWords (encCanonX base s).mem ((encFreezeXEntry base s).readReg64 .x0)
  savedY : encodeYLimb (encCanonY base s) = readWords (encCanonY base s).mem ((encFreezeYEntry base s).readReg64 .x0)
  target : (encCanonY base s).readReg64 .x19 = s.readReg64 .x0
  aligned : (((encodeStored base s).sp + 96#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, (encodeStored base s).mem.canRead
    ((encodeStored base s).sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure EncodeReferencePlacement (base : Word) (s : Arm64.State) : Prop
    extends EncodeAfterPowerPlacement base s where
  power : PowerReturnMath (base + 976#64) (encPowerEntry s)
  z : fieldAt (encPowerEntry s) ((encPowerEntry s).readReg64 .x0) = (encodingPoint s).z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
def nativeEncodingCalls {base s} (path : PointEncodePlacement base s)
    (input : EncodeReferencePlacement base s) : EncodingCalls (encodingPoint s) := by
  have power := powerReturned_reference path.power input.power
  rw [input.z] at power
  have x := (field_result .mul (encXEntry base s) path.xMul).value
  have y := (field_result .mul (encYEntry base s) path.yMul).value
  change RepresentsProduct (fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x1))
    (fieldAt (encXEntry base s) ((encXEntry base s).readReg64 .x2)) (encodingXProduct base s) at x
  change RepresentsProduct (fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x1))
    (fieldAt (encYEntry base s) ((encYEntry base s).readReg64 .x2)) (encodingYProduct base s) at y
  rw [input.x, input.inverseX] at x
  rw [input.y, input.inverseY] at y
  have frozenX := freezeResult (encFreezeXEntry base s) path.freezeXAccess
  have frozenY := freezeResult (encFreezeYEntry base s) path.freezeYAccess
  rw [input.rawX] at frozenX
  rw [input.rawY] at frozenY
  refine ⟨encodingInverse base s, encodingXProduct base s, encodingYProduct base s,
    encodeXLimb (encCanonY base s), encodeYLimb (encCanonY base s), power, x, y, ?_, ?_⟩
  · rw [input.savedX, show encCanonX base s = runDecoded freezeOps (encFreezeXEntry base s) by unfold encCanonX; rfl]
    exact frozenX
  · rw [input.savedY, show encCanonY base s = runDecoded freezeOps (encFreezeYEntry base s) by unfold encCanonY; rfl]
    exact frozenY

private theorem encodeRestore_mem (s : Arm64.State)
    (aligned : ((s.sp + 96#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded encodeRestore s).mem = s.mem := by
  unfold encodeRestore
  rw [leave_caller s 96#12 aligned readable]
  rfl

private theorem encodeStored_value (s : Arm64.State) (access : EncodeFinishAccess s) :
    fieldAt (encodedPointStored s) (s.readReg64 .x19) =
      (Crypto.Ed25519.PublicKey.setSignBit (encodeXLimb s) (encodeYLimb s)).bytes := by
  unfold fieldAt
  rw [(encodeFinish_effect s access).memory, readStoredWords]

attribute [local irreducible] encodeStored encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encodeReturned_reference {base s} (path : PointEncodePlacement base s)
    (input : EncodeReferencePlacement base s) :
    fieldAt (encodeReturned base s) (s.readReg64 .x0) = encode (encodingPoint s).point := by
  have stored := encodeStored_value (encCanonY base s) path.finish
  rw [input.target] at stored
  have shell : (encodeReturned base s).mem = (encodeStored base s).mem := by
    unfold encodeReturned
    exact encodeRestore_mem (encodeStored base s) input.aligned input.readable
  have storedOutput : fieldAt (encodeStored base s) (s.readReg64 .x0) =
      (Crypto.Ed25519.PublicKey.setSignBit (encodeXLimb (encCanonY base s)) (encodeYLimb (encCanonY base s))).bytes := by
    unfold encodeStored
    exact stored
  calc
    fieldAt (encodeReturned base s) (s.readReg64 .x0) =
        fieldAt (encodeStored base s) (s.readReg64 .x0) := by unfold fieldAt; rw [shell]
    _ = _ := storedOutput.trans (nativeEncodingCalls path input).result

end Crypto.Ed25519.PublicKey.ARM64
