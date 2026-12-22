import Proofs.Secp256k1Sign.RISCVStablePoint
import Proofs.Secp256k1Sign.RISCVPointKeep

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
attribute [local irreducible] pointEntry pointSetup pointEvents

structure PointContext (base : BitVec 64) (sp : BitVec 64) (s : CPU) : Prop where
  mul : Multiply.Context (base + destination .multiply) sp s
  affine : Affine.Context (base + destination .affine) sp s
  code : Loaded (program base) s.mem
  exec : CodeGrants SignImage.RISCV64.instructions base s
  parentClear : CodeClear sp 992 (program base)
  mulClear : CodeClear sp 992 (PointMul.RISCV64.imagesAt (base + destination .multiply))
  affineClear : CodeClear sp 992 (PointAffine.RISCV64.imagesAt (base + destination .affine))
  padded : ∀ i, (work sp 992).Disjoint
    (ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase (base + destination .affine)) i)
  aligned : base.toNat % 2 = 0

variable {base sp} {s t : CPU}

theorem PointContext.transfer (h : PointContext base sp s)
    (same : Stable s.mem t.mem sp 992) (w : NativeWindow t.mem sp 992) :
    PointContext base sp t := by
  exact ⟨h.mul.transport same w h.mulClear,h.affine.transport same w h.affineClear h.padded,
    stable_code same h.parentClear h.code,stable_exec same (h.parentClear ()) h.exec,
    h.parentClear,h.mulClear,h.affineClear,h.padded,h.aligned⟩

theorem PointContext.access (h : PointContext base (s.reg 2) s) {j : Bool}
    (pc : s.pc = base + BitVec.ofNat 64 (pointOffset j)) :
    PointAccess base j s := by
  exact ⟨pc,h.code,h.exec⟩

theorem PointContext.enter (h : PointContext base (s.reg 2) s) {j : Bool}
    (access : PointAccess base j s) :
    PointContext base (s.reg 2) (pointEntry j s) := by
  apply h.transfer (point_stable access.setup access.called)
  rw [access.called.memory,access.setup.memory]
  exact h.mul.window

theorem PointContext.multiply (h : PointContext base (s.reg 2) s)
    (pc : s.pc = base + BitVec.ofNat 64 (pointOffset true))
    (gen : ConstantSlots s.mem (s.reg 2)) {k : Nat} (key : (readLimbs s.mem (s.reg 2 + 488#64)).value = k) :
    Multiply.Ready base s k := by
  have access := h.access pc
  exact ⟨access,(h.enter access).mul,h.aligned,gen,key⟩

theorem PointContext.after_mul (h : PointContext base (s.reg 2) s)
    {k events} (path : Multiply.Path base s k events t) : PointContext base (t.reg 2) t := by
  rw [path.back.stack]
  exact h.transfer path.update.outside path.window

theorem PointContext.normalize (h : PointContext base (s.reg 2) s)
    {k events} (path : Multiply.Path base s k events t) :
    Affine.Ready base t (PointMul.reference k PublicKey.generator) := by
  have after := h.after_mul path
  have access := after.access (j := false) path.back.pc
  exact ⟨access,(after.enter access).affine,after.aligned,
    by rw [path.back.stack]; exact path.value⟩

theorem PointContext.after_affine (h : PointContext base (s.reg 2) s)
    {q events} (path : Affine.Path base s q events t) : PointContext base (t.reg 2) t := by
  rw [path.back.stack]
  exact h.transfer path.update.outside path.window

end Crypto.Secp256k1.Sign.RISCV64
