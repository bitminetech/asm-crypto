import Proofs.Secp256k1Verify.X86PointPair
import Proofs.X86_64.LinkedExecution

namespace Crypto.Secp256k1.Verify.X86_64
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure PointReturn (stage : Stage) (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + (BitVec.ofNat 64 (site (pointSite stage)) + 5#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  valid : t.regs.get .rbp = s.regs.get .rbp
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .rbx = s.regs.get .rbx

attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.back {base a s k q events t}
    (h : Multiply.Path base a s k q events t) :
    PointReturn .generator base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.pc.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · rw [h.result.stack,c.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide)]
    bv_omega
  · exact h.result.live
  · exact congrArg (fun z => z.2.2.2.2.2) (h.child.keeps_platform.trans h.launch.keeps_platform)
  · exact (h.result.registers 1).trans ((c.saved .rbp (by decide)).trans (p.saved .rbp (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 2).trans ((c.saved .r12 (by decide)).trans (p.saved .r12 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 3).trans ((c.saved .r13 (by decide)).trans (p.saved .r13 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 5).trans ((c.saved .r15 (by decide)).trans (p.saved .r15 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 0).trans ((c.saved .rbx (by decide)).trans (p.saved .rbx (by decide) (by decide) (by decide) (by decide)))

theorem Peer.Path.back {base a s k q events t}
    (h : Peer.Path base a s k q events t) :
    PointReturn .peer base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.pc.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · rw [h.result.stack,c.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide)]
    bv_omega
  · exact h.result.live
  · exact congrArg (fun z => z.2.2.2.2.2) (h.child.keeps_platform.trans h.launch.keeps_platform)
  · exact (h.result.registers 1).trans ((c.saved .rbp (by decide)).trans (p.saved .rbp (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 2).trans ((c.saved .r12 (by decide)).trans (p.saved .r12 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 3).trans ((c.saved .r13 (by decide)).trans (p.saved .r13 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 5).trans ((c.saved .r15 (by decide)).trans (p.saved .r15 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 0).trans ((c.saved .rbx (by decide)).trans (p.saved .rbx (by decide) (by decide) (by decide) (by decide)))

theorem Affine.Path.back {base a s q events t}
    (h : Affine.Path base a s q events t) :
    PointReturn .normalize base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.returns.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · rw [h.result.stack,c.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide)]
    bv_omega
  · exact h.result.live
  · exact congrArg (fun z => z.2.2.2.2.2) (h.child.keeps_platform.trans h.launch.keeps_platform)
  · exact (h.result.registers 1).trans ((c.saved .rbp (by decide)).trans (p.saved .rbp (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 2).trans ((c.saved .r12 (by decide)).trans (p.saved .r12 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 3).trans ((c.saved .r13 (by decide)).trans (p.saved .r13 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 5).trans ((c.saved .r15 (by decide)).trans (p.saved .r15 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.registers 0).trans ((c.saved .rbx (by decide)).trans (p.saved .rbx (by decide) (by decide) (by decide) (by decide)))

end Crypto.Secp256k1.Verify.X86_64
