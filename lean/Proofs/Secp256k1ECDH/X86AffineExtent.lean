import Proofs.Secp256k1ECDH.X86PublicAccepted

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Affine's nested multiplier is the same image as point-add's multiplier. -/
theorem affine_multiply_extent {base : Val} {a : Authority} {s : Cpu} (place : Placement base a s) :
    (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion (PointAffine.X86_64.powerBase (affineBase base))).Valid := by
  have h := place.mulExtents (.add (.field .mul))
  change (Crypto.Baseline.Region.mk (base + 4384#64 + 512#64 + 2656#64)
    (Crypto.Keccak256.byteLength Crypto.Ed25519.ScalarMulImage.X86_64.instructions)).Valid at h
  change (Crypto.Baseline.Region.mk (base + 7120#64 + 160#64 + 272#64)
    (Crypto.Keccak256.byteLength Crypto.Ed25519.ScalarMulImage.X86_64.instructions)).Valid
  have ha : base + 4384#64 + 512#64 + 2656#64 = base + 7120#64 + 160#64 + 272#64 := by bv_omega
  rw [← ha]
  exact h

end Crypto.Secp256k1.ECDH.X86_64
