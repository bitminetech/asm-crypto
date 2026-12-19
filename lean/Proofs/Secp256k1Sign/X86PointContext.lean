import Proofs.Secp256k1Sign.X86StablePoint
import Proofs.Secp256k1Sign.X86PointKeep

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Authority)

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
attribute [local irreducible] pointEntry pointSetup pointEvents

structure PointContext (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (sp : BitVec 64) (s : Cpu) : Prop where
  mul : Multiply.Context (base + destination os .multiply) sp a s
  affine : Affine.Context (base + destination os .affine) sp a s
  code : BoundCode os base a s
  target : ∀ j, canonical (base + destination os (armX86Operation (pointSite j))) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64 (site (pointSite j)) + 5#64) = true

variable {os base a sp} {s t : Cpu}

theorem PointContext.transfer (h : PointContext os base a sp s)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920) :
    PointContext os base a sp t := by
  exact ⟨h.mul.transport same,h.affine.transport same,
    ⟨stable_code same h.mul.window ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded,h.code.rights⟩,
    h.target,h.link⟩

theorem PointContext.access (h : PointContext os base a (s.regs.get .rsp) s) {j : Bool}
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset j)) :
    PointAccess os base a j s := by
  refine ⟨pc,h.code,live,h.target j,?_⟩
  intro p byte
  obtain ⟨k,hk,rfl⟩ := byte
  have fit := h.mul.window.toSpace.stack 0 8 (by decide)
  rw [Space.link_slot] at fit
  exact h.mul.window.output _ (fit.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ fit.1 k hk))

theorem PointContext.enter (h : PointContext os base a (s.regs.get .rsp) s) {j : Bool}
    (access : PointAccess os base a j s) :
    PointContext os base a (s.regs.get .rsp) (pointEntry os j s) := by
  apply h.transfer (point_stable h.mul.window.toSpace access.setup access.called)

theorem PointContext.multiply (h : PointContext os base a (s.regs.get .rsp) s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset true))
    (gen : ConstantSlots (byteView s.mem) (s.regs.get .rsp)) {k : Nat} (key : (readLimbs (byteView s.mem) (s.regs.get .rsp + 488#64)).value = k) :
    Multiply.Ready os base a s k := by
  have access := h.access live pc
  exact ⟨access,(h.enter access).mul,h.link true,gen,key⟩

theorem PointContext.after_mul (h : PointContext os base a (s.regs.get .rsp) s)
    {k events} (path : Multiply.Path os base a s k events t) : PointContext os base a (t.regs.get .rsp) t := by
  rw [path.back.stack]
  exact h.transfer path.update.outside

theorem PointContext.normalize (h : PointContext os base a (s.regs.get .rsp) s)
    {k events} (path : Multiply.Path os base a s k events t) :
    Affine.Ready os base a t (PointMul.reference k PublicKey.generator) := by
  have after := h.after_mul path
  have access := after.access path.back.live (j := false) path.back.pc
  exact ⟨access,(after.enter access).affine,after.link false,
    by rw [path.back.stack]; exact path.value⟩

theorem PointContext.after_affine (h : PointContext os base a (s.regs.get .rsp) s)
    {q events} (path : Affine.Path os base a s q events t) : PointContext os base a (t.regs.get .rsp) t := by
  rw [path.back.stack]
  exact h.transfer path.update.outside

end Crypto.Secp256k1.Sign.X86_64
