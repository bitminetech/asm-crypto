import Proofs.Ed25519PublicKey.X86PublicKeyABI
import Proofs.Ed25519PublicKey.X86ExpandReference
import Proofs.Ed25519PublicKey.X86EncodeReference
import Proofs.Ed25519PublicKey.X86ScalarBits

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (basePoint prefixPoint pruneScalar reference)
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte_pruned)
open Crypto.Reference.SHA512Block (hashSeed)

def signingScalar (seed : Vector UInt8 32) := pruneScalar (hashSeed seed)

attribute [local irreducible] publicExpanded publicMultiplied publicEncoded publicEncodeEntry
  publicMultiplyEntry mulPrefix

set_option maxHeartbeats 3500000 in
structure PublicKeyReferencePlacement (windows : Bool) (base : Val) (authority : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  expand : ExpandData windows (publicExpandEntry s) seed
  initial : accumulator (mulEntered (publicMultiplyEntry windows s)) = prefixPoint basePoint (signingScalar seed) 256 0
  mulData : ∀ i < 256, MulRoundData authority (mulPrefix (publicMultiplyEntry windows s) i) basePoint
  counter : ∀ i < 256, (mulAdded (mulPrefix (publicMultiplyEntry windows s) i)).regs.get .r12 =
    BitVec.ofNat 64 (255 - i)
  scalarMemory : ∀ i < 256, ∀ j : Fin 32,
    let loopState := mulAdded (mulPrefix (publicMultiplyEntry windows s) i)
    loopState.mem.read (loopState.regs.get .rbp + BitVec.ofNat 64 j.val) =
      (publicExpanded windows s).mem.read ((publicExpandEntry s).regs.get .rdi + BitVec.ofNat 64 j.val)
  mulReturn : MulReturnMath (publicMultiplyEntry windows s)
  encoder : EncodeReferencePlacement (base + 4672#64) (publicEncodeEntry windows s)
  pointRead : encodingPoint (publicEncodeEntry windows s) =
    pointAt (publicMultiplied windows s) ((publicMultiplyEntry windows s).regs.get .rdi)
  destination : (publicEncodeEntry windows s).regs.get .rdi = s.regs.get .rsi
  running : (publicEncoded windows base s).ms = none
  saved : PublicKeySavedFrame s (publicKeyReadyReturn windows base s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandedBit {windows base authority s seed} (path : PublicKeyPlacement windows base authority s)
    (data : PublicKeyReferencePlacement windows base authority s seed) (i : Nat) (bound : i < 256) :
    scalarSelected (mulAdded (mulPrefix (publicMultiplyEntry windows s) i)) =
      decide (signingScalar seed / 2 ^ (255 - i) % 2 = 1) := by
  let j : Fin 32 := ⟨(255 - i) / 8, by omega⟩
  have expand := expand_reference windows (base + 1040#64) authority (publicExpandEntry s) seed path.expand data.expand j
  have actual := data.scalarMemory i bound j
  have byte := actual.trans (show (publicExpanded windows s).mem.read
    ((publicExpandEntry s).regs.get .rdi + BitVec.ofNat 64 j.val) = _ by unfold publicExpanded; exact expand)
  exact scalarSelected_round _ (signingScalar seed) i bound (data.counter i bound)
    (byte.trans (scalarByte_pruned (hashSeed seed) j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeyReturned_reference {windows base authority s seed} (path : PublicKeyPlacement windows base authority s)
    (data : PublicKeyReferencePlacement windows base authority s seed) :
    fieldAt (publicKeyReturned windows base s) (s.regs.get .rsi) = reference seed ∧
      PublicKeyABI s (publicKeyReturned windows base s) := by
  have abi := publicKeyReturned_abi windows base s data.running data.saved
  have source : MulReferencePlacement authority (publicMultiplyEntry windows s) basePoint (signingScalar seed) :=
    ⟨data.initial, data.mulData, data.counter, fun i h => expandedBit path data i h⟩
  have point := mulReturned_reference path.multiply source data.mulReturn
  have nativePoint :
      (pointAt (publicMultiplied windows s) ((publicMultiplyEntry windows s).regs.get .rdi)).point =
        Crypto.Ed25519.PublicKey.scalarMul basePoint 256 (signingScalar seed) := by
    unfold publicMultiplied
    exact point
  have encoded := encodeReturned_reference path.encode data.encoder
  rw [data.pointRead, nativePoint, data.destination] at encoded
  have result : fieldAt (publicEncoded windows base s) (s.regs.get .rsi) = reference seed := by
    unfold publicEncoded
    exact encoded
  refine ⟨?_, abi.1⟩
  calc
    fieldAt (publicKeyReturned windows base s) (s.regs.get .rsi) =
        fieldAt (publicEncoded windows base s) (s.regs.get .rsi) := by
          unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords
          rw [abi.2]
    _ = _ := result

theorem publicKey_localResult {windows base authority s seed} (path : PublicKeyPlacement windows base authority s)
    (data : PublicKeyReferencePlacement windows base authority s seed) :
    PublicKeyExecution windows base authority s ∧
      fieldAt (publicKeyReturned windows base s) (s.regs.get .rsi) = reference seed ∧
      PublicKeyABI s (publicKeyReturned windows base s) :=
  ⟨publicKey_replays path, publicKeyReturned_reference path data⟩

end Crypto.Ed25519.PublicKey.X86_64
