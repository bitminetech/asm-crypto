import Proofs.Secp256k1Verify.RISCVPointKeep
import Proofs.Secp256k1Verify.RISCVAddPair
import Proofs.Secp256k1Verify.BufferUpdate
import Proofs.Secp256k1Verify.RISCVKeepRights

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000
attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Combine.Path.back {base s k q events t}
    (h : Combine.Path base s k q events t) :
    PointReturn .combine base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.returns.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · exact h.result.stack.trans ((c.saved 2 (by decide)).trans (p.saved 2 (by decide)))
  · exact (h.result.restored 7).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide)))
  · exact (h.result.restored 5).trans ((c.saved 20 (by decide)).trans (p.saved 20 (by decide)))
  · exact (h.result.restored 6).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide)))
  · exact (h.result.restored 10).trans ((c.saved 25 (by decide)).trans (p.saved 25 (by decide)))
  · exact (h.result.restored 4).trans ((c.saved 19 (by decide)).trans (p.saved 19 (by decide)))

theorem Combine.Path.update {base s k q events t} (h : Combine.Path base s k q events t) :
    BufferUpdate s.mem t.mem (s.reg 2) 992 384 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .combine s).reg 2#5 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have oeq : PointAdd.RISCV64.outputBuffer (pointEntry .combine s) = slotAt (s.reg 2) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 12 (by decide)).trans (prep.product (by decide)))
  have feq : PointAdd.RISCV64.reserved (pointEntry .combine s) = substack (s.reg 2) 0 592 := by
    rw [PointAdd.RISCV64.reserved,sp,Space.stack_zero]
  have out := h.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 592) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Combine.Path.window {base s k q events t} (h : Combine.Path base s k q events t) :
    NativeWindow t.mem (s.reg 2) 992 :=
  linked_window h.child h.before.env.window

end Crypto.Secp256k1.Verify.RISCV64
