import Proofs.Ed25519PublicKey.ARM64PublicKeyABI
import Proofs.Ed25519PublicKey.ARM64PointMulOutput
import Proofs.Ed25519PublicKey.ARM64EncodeReference
import Proofs.Ed25519PublicKey.ARM64ScalarBits

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (basePoint prefixPoint pruneScalar reference)
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte_pruned)
open Crypto.Reference.SHA512Block (Word hashSeed)

def signingScalar (seed : Vector UInt8 32) := pruneScalar (hashSeed seed)

attribute [local irreducible] publicKeyExpanded publicKeyMultiplied publicKeyEncoded publicKeyEncodeEntry
  publicKeyMultiplyEntry mulPrefix

set_option maxHeartbeats 3500000 in
structure PublicKeyReferencePlacement (windows : Bool) (base : Word) (s : Arm64.State)
    (seed : Vector UInt8 32) : Prop where
  expand : ExpandData windows (publicKeyExpandEntry s) seed
  initial : accumulator (mulEntered (publicKeyMultiplyEntry windows s)) = prefixPoint basePoint (signingScalar seed) 256 0
  mulData : ∀ i < 256, MulRoundData (mulPrefix (publicKeyMultiplyEntry windows s) i) basePoint
  counter : ∀ i < 256, (mulAdded (mulPrefix (publicKeyMultiplyEntry windows s) i)).readReg64 .x21 =
    BitVec.ofNat 64 (255 - i)
  scalarMemory : ∀ i < 256, ∀ j : Fin 32,
    let loopState := mulAdded (mulPrefix (publicKeyMultiplyEntry windows s) i)
    loopState.mem.read8 (loopState.readReg64 .x20 + BitVec.ofNat 64 j.val) =
      (publicKeyExpanded windows s).mem.read8 ((publicKeyExpandEntry s).readReg64 .x0 + BitVec.ofNat 64 j.val)
  mulReturn : MulReturnMath (publicKeyMultiplyEntry windows s)
  encoder : EncodeReferencePlacement (base + 3760#64) (publicKeyEncodeEntry windows s)
  pointRead : encodingPoint (publicKeyEncodeEntry windows s) =
    pointAt (publicKeyMultiplied windows s) ((publicKeyMultiplyEntry windows s).readReg64 .x0)
  destination : (publicKeyEncodeEntry windows s).readReg64 .x0 = s.readReg64 .x1
  running : (publicKeyEncoded windows base s).status = s.status
  saved : PublicKeySavedFrame s (publicKeyReadyReturn windows base s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem expandedBit {windows base s seed} (path : PublicKeyPlacement windows base s)
    (data : PublicKeyReferencePlacement windows base s seed) (i : Nat) (bound : i < 256) :
    scalarSelected (mulAdded (mulPrefix (publicKeyMultiplyEntry windows s) i)) =
      decide (signingScalar seed / 2 ^ (255 - i) % 2 = 1) := by
  let j : Fin 32 := ⟨(255 - i) / 8, by omega⟩
  have expand := expand_reference windows (base + 832#64) (publicKeyExpandEntry s) seed path.expand data.expand j
  have actual := data.scalarMemory i bound j
  have byte := actual.trans (show (publicKeyExpanded windows s).mem.read8
    ((publicKeyExpandEntry s).readReg64 .x0 + BitVec.ofNat 64 j.val) = _ by unfold publicKeyExpanded; exact expand)
  exact scalarSelected_round _ (signingScalar seed) i bound (data.counter i bound)
    (byte.trans (scalarByte_pruned (hashSeed seed) j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeyReturned_reference {windows base s seed} (path : PublicKeyPlacement windows base s)
    (data : PublicKeyReferencePlacement windows base s seed) :
    fieldAt (publicKeyReturned windows base s) (s.readReg64 .x1) = reference seed ∧
      PublicKeyABI s (publicKeyReturned windows base s) := by
  have abi := publicKeyReturned_abi windows base s data.running data.saved
  have source : MulReferencePlacement (base + 2352#64) (publicKeyMultiplyEntry windows s)
      basePoint (signingScalar seed) :=
    ⟨data.initial, data.mulData, data.counter, fun i h => expandedBit path data i h⟩
  have point := mulReturned_reference path.mul source data.mulReturn
  have nativePoint :
      (pointAt (publicKeyMultiplied windows s) ((publicKeyMultiplyEntry windows s).readReg64 .x0)).point =
        Crypto.Ed25519.PublicKey.scalarMul basePoint 256 (signingScalar seed) := by
    unfold publicKeyMultiplied
    exact point
  have encoded := encodeReturned_reference path.encode data.encoder
  rw [data.pointRead, nativePoint, data.destination] at encoded
  have result : fieldAt (publicKeyEncoded windows base s) (s.readReg64 .x1) = reference seed := by
    unfold publicKeyEncoded
    exact encoded
  refine ⟨?_, abi.1⟩
  calc
    fieldAt (publicKeyReturned windows base s) (s.readReg64 .x1) =
        fieldAt (publicKeyEncoded windows base s) (s.readReg64 .x1) := by
          unfold fieldAt
          rw [abi.2]
    _ = _ := result

end Crypto.Ed25519.PublicKey.ARM64
