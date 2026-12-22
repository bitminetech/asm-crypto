import Proofs.Secp256k1Verify.ARMPointPair
import Proofs.Secp256k1PointMul.ARMPlatform
import Proofs.Secp256k1PointAffine.ARMPlatform

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure PointReturn (stage : Stage) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + (BitVec.ofNat 64 (site (pointSite stage)) + 4#64)
  stack : t.sp = s.sp
  live : t.status = .Running
  ptr : t.readReg64 .x19 = s.readReg64 .x19
  valid : t.readReg64 .x22 = s.readReg64 .x22
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  platform : t.readReg64 .x18 = s.readReg64 .x18

attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.back {base s k q events t}
    (h : Multiply.Path base s k q events t) :
    PointReturn .generator base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.pc.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans (c.stack.trans p.stack)
  · exact h.result.live
  · exact (h.result.saved 2).trans ((c.saved 19 (by decide)).trans p.rptr)
  · exact (h.result.saved 5).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide) (by decide)))
  · exact (h.result.saved 6).trans ((c.saved 23 (by decide)).trans (p.saved 23 (by decide) (by decide)))
  · exact (h.result.saved 7).trans ((c.saved 24 (by decide)).trans (p.saved 24 (by decide) (by decide)))
  · exact (h.result.saved 9).trans ((c.saved 26 (by decide)).trans (p.saved 26 (by decide) (by decide)))
  · exact (h.result.saved 4).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide) (by decide)))
  · exact (PointMul.ARM64.platform_frame h.child).platform.trans
      ((c.saved 18 (by decide)).trans (p.saved 18 (by decide) (by decide)))

theorem Peer.Path.back {base s k q events t}
    (h : Peer.Path base s k q events t) :
    PointReturn .peer base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.pc.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans (c.stack.trans p.stack)
  · exact h.result.live
  · exact (h.result.saved 2).trans ((c.saved 19 (by decide)).trans p.rptr)
  · exact (h.result.saved 5).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide) (by decide)))
  · exact (h.result.saved 6).trans ((c.saved 23 (by decide)).trans (p.saved 23 (by decide) (by decide)))
  · exact (h.result.saved 7).trans ((c.saved 24 (by decide)).trans (p.saved 24 (by decide) (by decide)))
  · exact (h.result.saved 9).trans ((c.saved 26 (by decide)).trans (p.saved 26 (by decide) (by decide)))
  · exact (h.result.saved 4).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide) (by decide)))
  · exact (PointMul.ARM64.platform_frame h.child).platform.trans
      ((c.saved 18 (by decide)).trans (p.saved 18 (by decide) (by decide)))

theorem Affine.Path.back {base s q events t}
    (h : Affine.Path base s q events t) :
    PointReturn .normalize base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.returns.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans (c.stack.trans p.stack)
  · exact h.result.live
  · exact (h.result.registers 2).trans ((c.saved 19 (by decide)).trans p.rptr)
  · exact (h.result.registers 5).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide) (by decide)))
  · exact (h.result.registers 6).trans ((c.saved 23 (by decide)).trans (p.saved 23 (by decide) (by decide)))
  · exact (h.result.registers 7).trans ((c.saved 24 (by decide)).trans (p.saved 24 (by decide) (by decide)))
  · exact (h.result.registers 9).trans ((c.saved 26 (by decide)).trans (p.saved 26 (by decide) (by decide)))
  · exact (h.result.registers 4).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide) (by decide)))
  · exact (PointAffine.ARM64.platform_frame h.child).platform.trans
      ((c.saved 18 (by decide)).trans (p.saved 18 (by decide) (by decide)))

end Crypto.Secp256k1.Verify.ARM64
