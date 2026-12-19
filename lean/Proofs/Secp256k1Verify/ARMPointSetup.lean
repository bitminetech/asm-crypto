import Proofs.Secp256k1Verify.ARMAddReturn
import Proofs.Secp256k1Verify.ARMScalarChain
import Proofs.Secp256k1Verify.Memory

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference PointAdd.reference

variable {base s t}

theorem point_stable {j u} (prep : PointPrepared j s t)
    (call : Entered (pointSite j) base t u) :
    Stable s.mem u.mem (s.sp) 928 := by
  rw [call.memory,prep.memory]
  exact Stable.refl _ _ _

theorem PointContext.access (h : PointContext base (s.sp) s) {j : Stage}
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset j)) :
    PointAccess base j s := by
  exact ⟨pc,h.code,live⟩

theorem PointContext.enter (h : PointContext base (s.sp) s) {j : Stage}
    (access : PointAccess base j s) :
    PointContext base (s.sp) (pointEntry j s) := by
  apply h.transfer (point_stable access.setup access.called)
  rw [access.called.memory,access.setup.memory]
  exact h.mul.window

theorem PointContext.generatorReady (h : PointContext base (s.sp) s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset .generator))
    {u v} (left : Coordinates s.mem (s.sp + 96#64) u)
    (right : (readLimbs s.mem (s.sp + 672#64)).value = v) :
    Multiply.Ready base s v u := by
  have ac := h.access (j := .generator) live pc
  exact ⟨ac,(h.enter ac).mul,left,right⟩

theorem PointContext.afterMultiply (h : PointContext base (s.sp) s)
    {u v events} (p : Multiply.Path base s u v events t) :
    PointContext base (t.sp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside p.window

theorem PointContext.peerReady (h : PointContext base (s.sp) s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset .peer))
    {u v} (left : Coordinates s.mem (s.sp + 0#64) u)
    (right : (readLimbs s.mem (s.sp + 704#64)).value = v) :
    Peer.Ready base s v u := by
  have ac := h.access (j := .peer) live pc
  exact ⟨ac,(h.enter ac).mul,left,right⟩

theorem PointContext.afterPeer (h : PointContext base (s.sp) s)
    {u v events} (p : Peer.Path base s u v events t) :
    PointContext base (t.sp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside p.window

theorem PointContext.combineReady (h : PointContext base (s.sp) s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset .combine))
    {u v} (left : Coordinates s.mem (s.sp + 192#64) u)
    (right : Coordinates s.mem (s.sp + 288#64) v) :
    Combine.Ready base s u v := by
  have ac := h.access (j := .combine) live pc
  exact ⟨ac,(h.enter ac).mul,left,right⟩

theorem PointContext.afterCombine (h : PointContext base (s.sp) s)
    {u v events} (p : Combine.Path base s u v events t) :
    PointContext base (t.sp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside p.window

theorem PointContext.normalizeReady (h : PointContext base (s.sp) s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (pointOffset .normalize))
    {u} (left : Coordinates s.mem (s.sp + 384#64) u) :
    Affine.Ready base s u := by
  have ac := h.access (j := .normalize) live pc
  exact ⟨ac,(h.enter ac).affine,h.aligned,left⟩

theorem PointContext.afterAffine (h : PointContext base (s.sp) s)
    {u events} (p : Affine.Path base s u events t) :
    PointContext base (t.sp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside p.window

end Crypto.Secp256k1.Verify.ARM64
