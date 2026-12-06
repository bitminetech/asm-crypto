import Proofs.Ed25519PublicKey.RISCV64EncodeSail
import Proofs.Ed25519PublicKey.RISCV64EncodeOutput
import Proofs.Ed25519PublicKey.RISCV64PowerOutput
import Proofs.Ed25519Freeze.RISCV64Replay

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.X25519.Add (FieldElement Words ofLE_words)
open Crypto.X25519.Add.RISCV64 (memoryWords writeWords)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.Ed25519.PublicKey (EncodingCalls PointWords residue encode setSignBit)
open Crypto.X25519.Invert (ProductChain exponent)
open EthLib.Base.ByteOrder (ofLE)

private theorem freezeResult (s : CPU) :
    (memoryWords (freezeReturned s) (s.reg 10#5)).value = residue (fieldAt s (s.reg 11#5)) := by
  let reduced := Crypto.Ed25519.Freeze.reduceWords (memoryWords s (s.reg 11#5))
  obtain ⟨memory, _, canon⟩ := Crypto.Ed25519.Freeze.RISCV64.serial s
  have stored : (freezeReturned s).mem = writeWords s (s.reg 10#5) reduced := memory
  have word (i : Fin 4) :
      (freezeReturned s).mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) =
        Crypto.X25519.Mul.RISCV64.nthWord reduced i.val := by
    rw [stored, show writeWords s (s.reg 10#5) reduced =
      Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 10#5) (Crypto.X25519.Mul.RISCV64.nthWord reduced) 4 by
        simp [writeWords, Crypto.HMACSHA256.ARM64.writeWords, Crypto.X25519.Mul.RISCV64.nthWord]]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have a : (freezeReturned s).mem.read64 (s.reg 10#5) = reduced.low := by simpa using word ⟨0, by decide⟩
  have b : (freezeReturned s).mem.read64 (s.reg 10#5 + 8) = reduced.midLow := by
    have saved := word ⟨1, by decide⟩
    exact saved
  have c : (freezeReturned s).mem.read64 (s.reg 10#5 + 16) = reduced.midHigh := by
    have saved := word ⟨2, by decide⟩
    exact saved
  have d : (freezeReturned s).mem.read64 (s.reg 10#5 + 24) = reduced.high := word ⟨3, by decide⟩
  have storedWords : memoryWords (freezeReturned s) (s.reg 10#5) = reduced := by
    unfold memoryWords
    rw [a, b, c, d]
  rw [storedWords, ← ofLE_words]
  exact canon

def encodingPoint (s : CPU) := pointAt s (s.reg 11#5)
def encodingInverse (s : CPU) := fieldAt (encodeReciprocal s) ((encodePowerEntry s).reg 12#5)
def encodingXProduct (s : CPU) := fieldAt (encodeRawX s) ((encodeXEntry s).reg 10#5)
def encodingYProduct (s : CPU) := fieldAt (encodeRawY s) ((encodeYEntry s).reg 10#5)

structure EncodeReadBindings (s : CPU) : Prop where
  z : fieldAt (encodePowerEntry s) ((encodePowerEntry s).reg 10#5) = (encodingPoint s).z
  x : fieldAt (encodeXEntry s) ((encodeXEntry s).reg 11#5) = (encodingPoint s).x
  y : fieldAt (encodeYEntry s) ((encodeYEntry s).reg 11#5) = (encodingPoint s).y
  reciprocalX : fieldAt (encodeXEntry s) ((encodeXEntry s).reg 12#5) = encodingInverse s
  reciprocalY : fieldAt (encodeYEntry s) ((encodeYEntry s).reg 12#5) = encodingInverse s
  rawX : fieldAt (encodeFreezeXEntry s) ((encodeFreezeXEntry s).reg 11#5) = encodingXProduct s
  rawY : fieldAt (encodeFreezeYEntry s) ((encodeFreezeYEntry s).reg 11#5) = encodingYProduct s
  savedX : encodeXLimb (encodeCanonicalY s) = memoryWords (encodeCanonicalX s) ((encodeFreezeXEntry s).reg 10#5)
  savedY : encodeYLimb (encodeCanonicalY s) = memoryWords (encodeCanonicalY s) ((encodeFreezeYEntry s).reg 10#5)
  target : (encodeCanonicalY s).reg 8#5 = s.reg 10#5

attribute [local irreducible] execute powerLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure EncodeReferencePlacement (s : CPU) where
  readable : EncodeReadBindings s
  power : PowerReferenceInput (powerEntered (encodePowerEntry s))
    (fieldAt (encodePowerEntry s) ((encodePowerEntry s).reg 10#5))
  powerOutput : PowerOutputAccess (powerComputed (encodePowerEntry s))
  powerDst : (powerComputed (encodePowerEntry s)).reg 8#5 = (encodePowerEntry s).reg 12#5
  xEven : ((encodeXEntry s).reg 1#5).toNat % 2 = 0
  yEven : ((encodeYEntry s).reg 1#5).toNat % 2 = 0
  finish : StackOutputAccess (signReady (encodeCanonicalY s)) 64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private def nativeEncodingCalls (s : CPU) (inv : EncodeReferencePlacement s) : EncodingCalls (encodingPoint s) := by
  have powered := powerReturned_productChain (encodePowerEntry s) inv.power inv.powerOutput inv.powerDst
  have power : ProductChain (encodingPoint s).z 255 exponent (encodingInverse s) := by
    rw [inv.readable.z] at powered
    exact powered
  have x := (field_result .mul (encodeXEntry s) inv.xEven).value
  have mulX : RepresentsProduct (encodingPoint s).x (encodingInverse s) (encodingXProduct s) := by
    change RepresentsProduct (fieldAt (encodeXEntry s) ((encodeXEntry s).reg 11#5))
      (fieldAt (encodeXEntry s) ((encodeXEntry s).reg 12#5)) (encodingXProduct s) at x
    rw [inv.readable.x, inv.readable.reciprocalX] at x
    exact x
  have y := (field_result .mul (encodeYEntry s) inv.yEven).value
  have mulY : RepresentsProduct (encodingPoint s).y (encodingInverse s) (encodingYProduct s) := by
    change RepresentsProduct (fieldAt (encodeYEntry s) ((encodeYEntry s).reg 11#5))
      (fieldAt (encodeYEntry s) ((encodeYEntry s).reg 12#5)) (encodingYProduct s) at y
    rw [inv.readable.y, inv.readable.reciprocalY] at y
    exact y
  exact ⟨encodingInverse s, encodingXProduct s, encodingYProduct s,
    encodeXLimb (encodeCanonicalY s), encodeYLimb (encodeCanonicalY s), power, mulX, mulY,
    by rw [inv.readable.savedX, ← inv.readable.rawX]; exact freezeResult (encodeFreezeXEntry s),
    by rw [inv.readable.savedY, ← inv.readable.rawY]; exact freezeResult (encodeFreezeYEntry s)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encodeReturned_reference (s : CPU) (inv : EncodeReferencePlacement s) :
    fieldAt (encodeReturned s) (s.reg 10#5) = encode (encodingPoint s).point := by
  let before := encodeCanonicalY s
  let stored := encodeStored s
  let out := encodeReturned s
  have saved := encodeFinish_value before inv.finish
  rw [show before.reg 8#5 = s.reg 10#5 from inv.readable.target] at saved
  have memory : out.mem = stored.mem := caller_return_memory 96 stored
  have returned := fieldAt_agrees stored out (s.reg 10#5)
    (fun j => congrArg (fun m : Arm64.Memory => m.cells (s.reg 10#5 + BitVec.ofNat 64 j.val)) memory)
  exact returned.trans (saved.trans (nativeEncodingCalls s inv).result)

end Crypto.Ed25519.PublicKey.RISCV64
