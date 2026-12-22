import Proofs.Secp256k1Verify.X86StablePoint

namespace Crypto.Secp256k1.Verify.X86_64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Authority)

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000

structure PointContext (base : BitVec 64) (a : Authority) (sp : BitVec 64) (s : Cpu) : Prop where
  mul : Multiply.Context (base + destination .multiply) sp a s
  affine : Affine.Context (base + destination .affine) sp a s
  code : BoundCode base a s
  target : ∀ j, canonical (base + destination (operation j)) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64 (site j) + 5#64) = true

variable {base a sp} {s t : Cpu}

theorem PointContext.transfer (h : PointContext base a sp s)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920) :
    PointContext base a sp t := by
  exact ⟨h.mul.transport same,h.affine.transport same,
    ⟨stable_code same h.mul.window ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded,h.code.rights⟩,
    h.target,h.link⟩

end Crypto.Secp256k1.Verify.X86_64
