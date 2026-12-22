import Proofs.Secp256k1Sign.ARMStablePoint
import Proofs.Secp256k1Sign.ARMPointKeep

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Arm64 (State)

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
attribute [local irreducible] pointEntry pointSetup pointEvents

structure PointContext (os : SignImage.ARM64.System) (base : BitVec 64) (sp : BitVec 64) (s : State) : Prop where
  mul : Multiply.Context (base + destination os .multiply) sp s
  affine : Affine.Context (base + destination os .affine) sp s
  code : (program os base ()).CodeLoaded s.mem
  parentClear : CodeClear sp 928 (program os base ())
  mulClear : ∀ i, CodeClear sp 928 (PointMul.ARM64.imageAt (base + destination os .multiply) i)
  affineClear : ∀ i, CodeClear sp 928 (PointAffine.ARM64.imageAt (base + destination os .affine) i)
  aligned : base.toNat % 4 = 0

variable {os base sp} {s t : State}

theorem PointContext.transfer (h : PointContext os base sp s)
    (same : Stable s.mem t.mem sp 928) (w : NativeWindow t.mem sp 928) :
    PointContext os base sp t := by
  exact ⟨h.mul.transport same w h.mulClear,h.affine.transport same w h.affineClear,
    stable_code same h.parentClear h.code,
    h.parentClear,h.mulClear,h.affineClear,h.aligned⟩

theorem PointContext.access (h : PointContext os base (s.sp) s) {j : Bool}
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset j)) :
    PointAccess os base j s := by
  exact ⟨pc,h.code,live⟩

theorem PointContext.enter (h : PointContext os base (s.sp) s) {j : Bool}
    (access : PointAccess os base j s) :
    PointContext os base (s.sp) (pointEntry os j s) := by
  apply h.transfer (point_stable access.setup access.called)
  rw [access.called.memory,access.setup.memory]
  exact h.mul.window

theorem PointContext.multiply (h : PointContext os base (s.sp) s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset true))
    (gen : ConstantSlots s.mem (s.sp)) {k : Nat} (key : (readLimbs s.mem (s.sp + 488#64)).value = k) :
    Multiply.Ready os base s k := by
  have access := h.access live pc
  exact ⟨access,(h.enter access).mul,gen,key⟩

theorem PointContext.after_mul (h : PointContext os base (s.sp) s)
    {k events} (path : Multiply.Path os base s k events t) : PointContext os base (t.sp) t := by
  rw [path.back.stack]
  exact h.transfer path.update.outside path.window

theorem PointContext.normalize (h : PointContext os base (s.sp) s)
    {k events} (path : Multiply.Path os base s k events t) :
    Affine.Ready os base t (PointMul.reference k PublicKey.generator) := by
  have after := h.after_mul path
  have access := after.access path.back.live (j := false) path.back.pc
  exact ⟨access,(after.enter access).affine,after.aligned,
    by rw [path.back.stack]; exact path.value⟩

theorem PointContext.after_affine (h : PointContext os base (s.sp) s)
    {q events} (path : Affine.Path os base s q events t) : PointContext os base (t.sp) t := by
  rw [path.back.stack]
  exact h.transfer path.update.outside path.window

end Crypto.Secp256k1.Sign.ARM64
