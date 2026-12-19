import Proofs.Secp256k1Verify.X86AddReturn
import Proofs.Secp256k1Verify.X86ScalarChain
import Proofs.Secp256k1Verify.Memory

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference PointAdd.reference

variable {base a s t}

theorem point_stable {j u} (w : Space (s.regs.get .rsp) 920)
    (prep : PointPrepared j s t)
    (call : Entered (pointSite j) base t u) :
    Stable (byteView s.mem) (byteView u.mem) (s.regs.get .rsp) 920 := by
  rw [call.memory,prep.memory,prep.saved .rsp (by decide) (by decide) (by decide) (by decide),byteView_write64]
  exact Stable.push w (by decide) _

theorem PointContext.access (h : PointContext base a (s.regs.get .rsp) s) {j : Stage}
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset j)) :
    PointAccess base a j s := by
  refine ⟨pc,h.code,live,h.target (pointSite j),?_⟩
  intro p byte
  obtain ⟨k,hk,rfl⟩ := byte
  have fit := h.mul.window.toSpace.stack 0 8 (by decide)
  rw [Space.link_slot] at fit
  exact h.mul.window.output _ (fit.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ fit.1 k hk))

theorem PointContext.enter (h : PointContext base a (s.regs.get .rsp) s) {j : Stage}
    (access : PointAccess base a j s) :
    PointContext base a (s.regs.get .rsp) (pointEntry j s) := by
  apply h.transfer (point_stable h.mul.window.toSpace access.setup access.called)

theorem PointContext.generatorReady (h : PointContext base a (s.regs.get .rsp) s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset .generator))
    {u v} (left : Coordinates (byteView s.mem) (s.regs.get .rsp + 96#64) u)
    (right : (readLimbs (byteView s.mem) (s.regs.get .rsp + 672#64)).value = v) :
    Multiply.Ready base a s v u := by
  have ac := h.access (j := .generator) live pc
  exact ⟨ac,(h.enter ac).mul,h.link (pointSite .generator),left,right⟩

theorem PointContext.afterMultiply (h : PointContext base a (s.regs.get .rsp) s)
    {u v events} (p : Multiply.Path base a s u v events t) :
    PointContext base a (t.regs.get .rsp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside

theorem PointContext.peerReady (h : PointContext base a (s.regs.get .rsp) s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset .peer))
    {u v} (left : Coordinates (byteView s.mem) (s.regs.get .rsp + 0#64) u)
    (right : (readLimbs (byteView s.mem) (s.regs.get .rsp + 704#64)).value = v) :
    Peer.Ready base a s v u := by
  have ac := h.access (j := .peer) live pc
  exact ⟨ac,(h.enter ac).mul,h.link (pointSite .peer),left,right⟩

theorem PointContext.afterPeer (h : PointContext base a (s.regs.get .rsp) s)
    {u v events} (p : Peer.Path base a s u v events t) :
    PointContext base a (t.regs.get .rsp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside

theorem PointContext.combineReady (h : PointContext base a (s.regs.get .rsp) s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset .combine))
    {u v} (left : Coordinates (byteView s.mem) (s.regs.get .rsp + 192#64) u)
    (right : Coordinates (byteView s.mem) (s.regs.get .rsp + 288#64) v) :
    Combine.Ready base a s u v := by
  have ac := h.access (j := .combine) live pc
  exact ⟨ac,(h.enter ac).mul,h.link (pointSite .combine),left,right⟩

theorem PointContext.afterCombine (h : PointContext base a (s.regs.get .rsp) s)
    {u v events} (p : Combine.Path base a s u v events t) :
    PointContext base a (t.regs.get .rsp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside

theorem PointContext.normalizeReady (h : PointContext base a (s.regs.get .rsp) s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (pointOffset .normalize))
    {u} (left : Coordinates (byteView s.mem) (s.regs.get .rsp + 384#64) u) :
    Affine.Ready base a s u := by
  have ac := h.access (j := .normalize) live pc
  exact ⟨ac,(h.enter ac).affine,h.link (pointSite .normalize),left⟩

theorem PointContext.afterAffine (h : PointContext base a (s.regs.get .rsp) s)
    {u events} (p : Affine.Path base a s u events t) :
    PointContext base a (t.regs.get .rsp) t := by
  rw [p.back.stack]
  exact h.transfer p.update.outside

end Crypto.Secp256k1.Verify.X86_64
