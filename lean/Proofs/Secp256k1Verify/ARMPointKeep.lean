import Proofs.Secp256k1Verify.ARMPointReturn
import Proofs.Secp256k1Verify.BufferUpdate
import Proofs.Secp256k1Sign.ARMKeepRights

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.Baseline (Region)
open Arm64 (State)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000
attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.update {base s k q events t} (h : Multiply.Path base s k q events t) :
    BufferUpdate s.mem t.mem (s.sp) 928 192 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .generator s).sp = s.sp := call.stack.trans prep.stack
  have oeq : PointMul.ARM64.outputBuffer (pointEntry .generator s) = slotAt (s.sp) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.ARM64.callerStack (pointEntry .generator s) = substack (s.sp) 0 928 := by
    rw [PointMul.ARM64.callerStack,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 928) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Multiply.Path.window {base s k q events t} (h : Multiply.Path base s k q events t) :
    NativeWindow t.mem (s.sp) 928 :=
  h.before.env.window.keep (Sign.ARM64.linked_grants h.child)

theorem Peer.Path.update {base s k q events t} (h : Peer.Path base s k q events t) :
    BufferUpdate s.mem t.mem (s.sp) 928 288 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .peer s).sp = s.sp := call.stack.trans prep.stack
  have oeq : PointMul.ARM64.outputBuffer (pointEntry .peer s) = slotAt (s.sp) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.ARM64.callerStack (pointEntry .peer s) = substack (s.sp) 0 928 := by
    rw [PointMul.ARM64.callerStack,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 928) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Peer.Path.window {base s k q events t} (h : Peer.Path base s k q events t) :
    NativeWindow t.mem (s.sp) 928 :=
  h.before.env.window.keep (Sign.ARM64.linked_grants h.child)

theorem Affine.Path.update {base s q events t} (h : Affine.Path base s q events t) :
    BufferUpdate s.mem t.mem (s.sp) 928 480 64 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .normalize s).sp = s.sp := call.stack.trans prep.stack
  have oeq : PointAffine.ARM64.outputBuffer (pointEntry .normalize s) = slotAt (s.sp) 480 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved 1 (by decide)).trans prep.second)
  have feq : PointAffine.ARM64.stackBuffer (pointEntry .normalize s) = substack (s.sp) 0 336 := by
    rw [PointAffine.ARM64.stackBuffer,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 336) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Affine.Path.window {base s q events t} (h : Affine.Path base s q events t) :
    NativeWindow t.mem (s.sp) 928 :=
  h.before.env.window.keep (Sign.ARM64.linked_grants h.child)

end Crypto.Secp256k1.Verify.ARM64
