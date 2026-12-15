import Proofs.Secp256k1PublicKey.X86Functional

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Affine's nested multiplier is the same image as point-add's multiplier. -/
theorem affine_multiply_extent {base : Val} {a : Authority} {s : Cpu} (place : Placement base a s) :
    (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion (PointAffine.X86_64.powerBase (affineBase base))).Valid := by
  have h := place.mulExtents (.add (.field .mul))
  change (Crypto.Baseline.Region.mk (base + 5024#64 + 512#64 + 2656#64)
    (Crypto.Keccak256.byteLength Crypto.Ed25519.ScalarMulImage.X86_64.instructions)).Valid at h
  change (Crypto.Baseline.Region.mk (base + 7760#64 + 160#64 + 272#64)
    (Crypto.Keccak256.byteLength Crypto.Ed25519.ScalarMulImage.X86_64.instructions)).Valid
  have ha : base + 5024#64 + 512#64 + 2656#64 = base + 7760#64 + 160#64 + 272#64 := by bv_omega
  rw [← ha]
  exact h

/-- The top-level execution needs only the modular-power image's own extent;
its nested multiplier extent follows from the point-multiply placement. -/
theorem native_execution_with_power_extent {base : Val} {a : Authority} {s : Cpu}
    (c : Entry base a s) (place : Placement base a s) (lit : TableValues base s)
    (power : (Crypto.Secp256k1.ModPow.X86_64.codeRegion
      (PointAffine.X86_64.powerBase (affineBase base))).Valid) :
    ∃ out events, Crypto.X86_64.Linked.LinkedReplay (family base) a s events out ∧
      NativeResult s out ∧ events.length ≤ nativeBound :=
  native_execution c place lit ⟨power, affine_multiply_extent place⟩

end Crypto.Secp256k1.PublicKey.X86_64
