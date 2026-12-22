import Proofs.Secp256k1Verify.ARMPointKeep
import Proofs.Secp256k1Verify.ARMAddPair
import Proofs.Secp256k1PointAdd.ARMPlatform
import Proofs.Secp256k1Verify.BufferUpdate
import Proofs.Secp256k1Sign.ARMKeepRights

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.Baseline (Region)
open Arm64 (State)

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
  · exact h.result.stack.trans (c.stack.trans p.stack)
  · exact h.result.live
  · exact (h.result.registers 2).trans ((c.saved 19 (by decide)).trans p.rptr)
  · exact (h.result.registers 5).trans ((c.saved 22 (by decide)).trans (p.saved 22 (by decide) (by decide)))
  · exact (h.result.registers 6).trans ((c.saved 23 (by decide)).trans (p.saved 23 (by decide) (by decide)))
  · exact (h.result.registers 7).trans ((c.saved 24 (by decide)).trans (p.saved 24 (by decide) (by decide)))
  · exact (h.result.registers 9).trans ((c.saved 26 (by decide)).trans (p.saved 26 (by decide) (by decide)))
  · exact (h.result.registers 4).trans ((c.saved 21 (by decide)).trans (p.saved 21 (by decide) (by decide)))
  · exact (PointAdd.ARM64.platform_frame h.child).platform.trans
      ((c.saved 18 (by decide)).trans (p.saved 18 (by decide) (by decide)))

theorem Combine.Path.update {base s k q events t} (h : Combine.Path base s k q events t) :
    BufferUpdate s.mem t.mem (s.sp) 928 384 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .combine s).sp = s.sp := call.stack.trans prep.stack
  have oeq : PointAdd.ARM64.outputBuffer (pointEntry .combine s) = slotAt (s.sp) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product (by decide)))
  have feq : PointAdd.ARM64.stackBuffer (pointEntry .combine s) = substack (s.sp) 0 544 := by
    rw [PointAdd.ARM64.stackBuffer,sp,Space.stack_zero]; rfl
  have out := h.result.frame
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 544) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Combine.Path.window {base s k q events t} (h : Combine.Path base s k q events t) :
    NativeWindow t.mem (s.sp) 928 :=
  h.before.env.window.keep (Sign.ARM64.linked_grants h.child)

end Crypto.Secp256k1.Verify.ARM64
