import Proofs.Ed25519PublicKey.RISCV64PublicKeyOperands
import Proofs.Ed25519PublicKey.RISCV64CalleeABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey (reference)

structure PublicKeyLocalResult (s : CPU) (seed : Vector UInt8 32) : Prop where
  bytes : fieldAt (publicKeyReturned s) (s.reg 11#5) = reference seed
  status : (publicKeyReturned s).reg 10#5 = 0#64
  abi : PointCoreABI s (publicKeyReturned s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_localSailResult (s : CPU) (seed : Vector UInt8 32)
    (place : PublicKeyPlacement s) (inputs : PublicKeyReadPlacement s seed) (frame : PublicKeyFrameAtReturn s)
    (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ events next, NativePath 0 m s events next (publicKeyReturned s) ∧ StateAgrees next (publicKeyReturned s) ∧
      SystemRegistersAgree m next ∧ PublicKeyLocalResult s seed := by
  obtain ⟨events, next, run, agrees, sys⟩ := publicKey_sail s seed inputs.expand place m board start
  exact ⟨events, next, run, agrees, sys, publicKeyReturned_referenceFromOperands s seed inputs,
    publicKeyReturned_status s, publicKeyReturned_abi s frame⟩

end Crypto.Ed25519.PublicKey.RISCV64
