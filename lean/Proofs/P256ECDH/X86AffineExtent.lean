import Proofs.P256ECDH.X86PublicAccepted

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Affine's nested multiplier is the same image as point-add's multiplier. -/
theorem affine_multiply_extent {base : Val} {a : Authority} {s : Cpu} (place : Placement base a s) :
    (Crypto.P256.ModPow.X86_64.childCodeRegion (PointAffine.X86_64.powerBase (affineBase base))).Valid := by
  have h := place.mulExtents (.add (.field .mul))
  change (Crypto.Baseline.Region.mk (base + 4192#64 + 512#64 + 3456#64)
    (Crypto.Keccak256.byteLength Crypto.P256.ModMul.X86_64.instructions)).Valid at h
  change (Crypto.Baseline.Region.mk (base + 7760#64 + 176#64 + 224#64)
    (Crypto.Keccak256.byteLength Crypto.P256.ModMul.X86_64.instructions)).Valid
  have ha : base + 4192#64 + 512#64 + 3456#64 = base + 7760#64 + 176#64 + 224#64 := by bv_omega
  rw [← ha]
  exact h

end Crypto.P256.ECDH.X86_64
