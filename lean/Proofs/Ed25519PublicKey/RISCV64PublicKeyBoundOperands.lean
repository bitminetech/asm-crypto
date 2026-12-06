import Proofs.Ed25519PublicKey.RISCV64PublicKeyLocalResult
import Proofs.Ed25519PublicKey.RISCV64CallerArgumentGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort

attribute [local irreducible] mulLoop expandReturned mulReturned pointMulEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
def boundOperands_readPlacement (s : CPU) (seed : Vector UInt8 32)
    (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (mul : MulOperandPlacement s) (output : PointOutputDisjoint (mulComputed (publicKeyMultiplyEntry s)))
    (encoder : EncodeReferencePlacement (publicKeyEncodeEntry s))
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (multiplied : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s)) :
    PublicKeyReadPlacement s seed :=
  ⟨expand, mul, output, encoder,
    publicKeyPoint_argument s (multiplied.stack.trans (publicKeyMultiply_entryStack s)),
    publicKeyEncode_destination s expanded multiplied⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_boundOperandSailResult (s : CPU) (seed : Vector UInt8 32)
    (place : PublicKeyPlacement s)
    (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (mul : MulOperandPlacement s) (output : PointOutputDisjoint (mulComputed (publicKeyMultiplyEntry s)))
    (encoder : EncodeReferencePlacement (publicKeyEncodeEntry s))
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (multiplied : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s))
    (frame : PublicKeyFrameAtReturn s) (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ events next, NativePath 0 m s events next (publicKeyReturned s) ∧ StateAgrees next (publicKeyReturned s) ∧
      SystemRegistersAgree m next ∧ PublicKeyLocalResult s seed := by
  exact publicKey_localSailResult s seed place
    (boundOperands_readPlacement s seed expand mul output encoder expanded multiplied) frame m board start

end Crypto.Ed25519.PublicKey.RISCV64
