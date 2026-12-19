import Proofs.Secp256k1Verify.RISCVPointPair

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure PointReturn (stage : Stage) (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + (BitVec.ofNat 64 (site (pointSite stage)) + 4#64)
  stack : t.reg 2 = s.reg 2
  valid : t.reg 22 = s.reg 22
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19

attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.back {base s k q events t}
    (h : Multiply.Path base s k q events t) :
    PointReturn .generator base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.pc.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans ((c.saved 2 (by decide)).trans (p.saved 2 (by decide)))
  · exact (h.result.savedRegs 7).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide)))
  · exact (h.result.savedRegs 5).trans ((c.saved 20 (by decide)).trans (p.saved 20 (by decide)))
  · exact (h.result.savedRegs 6).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide)))
  · exact (h.result.savedRegs 10).trans ((c.saved 25 (by decide)).trans (p.saved 25 (by decide)))
  · exact (h.result.savedRegs 4).trans ((c.saved 19 (by decide)).trans (p.saved 19 (by decide)))

theorem Peer.Path.back {base s k q events t}
    (h : Peer.Path base s k q events t) :
    PointReturn .peer base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.pc.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans ((c.saved 2 (by decide)).trans (p.saved 2 (by decide)))
  · exact (h.result.savedRegs 7).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide)))
  · exact (h.result.savedRegs 5).trans ((c.saved 20 (by decide)).trans (p.saved 20 (by decide)))
  · exact (h.result.savedRegs 6).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide)))
  · exact (h.result.savedRegs 10).trans ((c.saved 25 (by decide)).trans (p.saved 25 (by decide)))
  · exact (h.result.savedRegs 4).trans ((c.saved 19 (by decide)).trans (p.saved 19 (by decide)))

theorem Affine.Path.back {base s q events t}
    (h : Affine.Path base s q events t) :
    PointReturn .normalize base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.returns.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans ((c.saved 2 (by decide)).trans (p.saved 2 (by decide)))
  · exact (h.result.registers 7).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide)))
  · exact (h.result.registers 5).trans ((c.saved 20 (by decide)).trans (p.saved 20 (by decide)))
  · exact (h.result.registers 6).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide)))
  · exact (h.result.registers 10).trans ((c.saved 25 (by decide)).trans (p.saved 25 (by decide)))
  · exact (h.result.registers 4).trans ((c.saved 19 (by decide)).trans (p.saved 19 (by decide)))

end Crypto.Secp256k1.Verify.RISCV64
