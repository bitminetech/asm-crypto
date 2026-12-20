import Proofs.P256Verify.RISCVStablePoint

namespace Crypto.P256.Verify.RISCV64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000

structure PointContext (base : BitVec 64) (sp : BitVec 64) (s : CPU) : Prop where
  mul : Multiply.Context (base + destination .multiply) sp s
  affine : Affine.Context (base + destination .affine) sp s
  code : Loaded (program base) s.mem
  exec : CodeGrants VerifyImage.RISCV64.instructions base s
  parentClear : CodeClear sp 992 (program base)
  mulClear : CodeClear sp 992 (PointMul.RISCV64.imagesAt (base + destination .multiply))
  affineClear : CodeClear sp 992 (PointAffine.RISCV64.imagesAt (base + destination .affine))
  padded : ∀ i, (work sp 992).Disjoint
    (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase (base + destination .affine)) i)
  aligned : base.toNat % 2 = 0

variable {base sp} {s t : CPU}

theorem PointContext.transfer (h : PointContext base sp s)
    (same : Stable s.mem t.mem sp 992) (w : NativeWindow t.mem sp 992) :
    PointContext base sp t := by
  exact ⟨h.mul.transport same w h.mulClear,h.affine.transport same w h.affineClear h.padded,
    stable_code same h.parentClear h.code,stable_exec same (h.parentClear ()) h.exec,
    h.parentClear,h.mulClear,h.affineClear,h.padded,h.aligned⟩

end Crypto.P256.Verify.RISCV64
