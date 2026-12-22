import Proofs.Secp256k1Verify.RISCVPointReturn
import Proofs.Secp256k1Verify.BufferUpdate
import Proofs.Secp256k1Verify.RISCVKeepRights

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000
attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.update {base s k q events t} (h : Multiply.Path base s k q events t) :
    BufferUpdate s.mem t.mem (s.reg 2) 992 192 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .generator s).reg 2#5 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have oeq : PointMul.RISCV64.output (pointEntry .generator s) = slotAt (s.reg 2) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 12 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.RISCV64.frame (pointEntry .generator s) = substack (s.reg 2) 0 992 := by
    rw [PointMul.RISCV64.frame,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 992) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Multiply.Path.window {base s k q events t} (h : Multiply.Path base s k q events t) :
    NativeWindow t.mem (s.reg 2) 992 :=
  linked_window h.child h.before.env.window

theorem Peer.Path.update {base s k q events t} (h : Peer.Path base s k q events t) :
    BufferUpdate s.mem t.mem (s.reg 2) 992 288 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .peer s).reg 2#5 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have oeq : PointMul.RISCV64.output (pointEntry .peer s) = slotAt (s.reg 2) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 12 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.RISCV64.frame (pointEntry .peer s) = substack (s.reg 2) 0 992 := by
    rw [PointMul.RISCV64.frame,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 992) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Peer.Path.window {base s k q events t} (h : Peer.Path base s k q events t) :
    NativeWindow t.mem (s.reg 2) 992 :=
  linked_window h.child h.before.env.window

theorem Affine.Path.update {base s q events t} (h : Affine.Path base s q events t) :
    BufferUpdate s.mem t.mem (s.reg 2) 992 480 64 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .normalize s).reg 2 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have oeq : PointAffine.RISCV64.outputBuffer (pointEntry .normalize s) = slotAt (s.reg 2) 480 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved 11 (by decide)).trans prep.second)
  have feq : PointAffine.RISCV64.stackBuffer (pointEntry .normalize s) = substack (s.reg 2) 0 400 := by
    rw [PointAffine.RISCV64.stackBuffer,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 400) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Affine.Path.window {base s q events t} (h : Affine.Path base s q events t) :
    NativeWindow t.mem (s.reg 2) 992 :=
  linked_window h.child h.before.env.window

end Crypto.Secp256k1.Verify.RISCV64
