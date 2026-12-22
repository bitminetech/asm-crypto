import Proofs.Secp256k1Verify.ARMStablePoint

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Arm64 (State)

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000

structure PointContext (base : BitVec 64) (sp : BitVec 64) (s : State) : Prop where
  mul : Multiply.Context (base + destination .multiply) sp s
  affine : Affine.Context (base + destination .affine) sp s
  code : (program base ()).CodeLoaded s.mem
  parentClear : CodeClear sp 928 (program base ())
  mulClear : ∀ i, CodeClear sp 928 (PointMul.ARM64.imageAt (base + destination .multiply) i)
  affineClear : ∀ i, CodeClear sp 928 (PointAffine.ARM64.imageAt (base + destination .affine) i)
  aligned : base.toNat % 4 = 0

variable {base sp} {s t : State}

theorem PointContext.transfer (h : PointContext base sp s)
    (same : Stable s.mem t.mem sp 928) (w : NativeWindow t.mem sp 928) :
    PointContext base sp t := by
  exact ⟨h.mul.transport same w h.mulClear,h.affine.transport same w h.affineClear,
    stable_code same h.parentClear h.code,
    h.parentClear,h.mulClear,h.affineClear,h.aligned⟩

end Crypto.Secp256k1.Verify.ARM64
