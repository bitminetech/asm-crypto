import Proofs.Secp256k1Sign.ARMPointReturn
import Proofs.Secp256k1Sign.BufferUpdate
import Proofs.Secp256k1Sign.ARMKeepRights

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (Region)
open Arm64 (State)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000
attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.update {os base s k events t} (h : Multiply.Path os base s k events t) :
    BufferUpdate s.mem t.mem (s.sp) 928 616 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry os true s).sp = s.sp := call.stack.trans prep.stack
  have oeq : PointMul.ARM64.outputBuffer (pointEntry os true s) = slotAt (s.sp) 616 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 2 (by decide)).trans (prep.product rfl))
  have feq : PointMul.ARM64.callerStack (pointEntry os true s) = substack (s.sp) 0 928 := by
    rw [PointMul.ARM64.callerStack,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 928) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Multiply.Path.window {os base s k events t} (h : Multiply.Path os base s k events t) :
    NativeWindow t.mem (s.sp) 928 :=
  h.before.env.window.keep (linked_grants h.child)

theorem Affine.Path.update {os base s q events t} (h : Affine.Path os base s q events t) :
    BufferUpdate s.mem t.mem (s.sp) 928 712 64 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry os false s).sp = s.sp := call.stack.trans prep.stack
  have oeq : PointAffine.ARM64.outputBuffer (pointEntry os false s) = slotAt (s.sp) 712 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved 1 (by decide)).trans prep.second)
  have feq : PointAffine.ARM64.stackBuffer (pointEntry os false s) = substack (s.sp) 0 336 := by
    rw [PointAffine.ARM64.stackBuffer,sp,Space.stack_zero]
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 336) (by decide)
  intro p stack output _
  rw [out _ stack output,call.memory,prep.memory]

theorem Affine.Path.window {os base s q events t} (h : Affine.Path os base s q events t) :
    NativeWindow t.mem (s.sp) 928 :=
  h.before.env.window.keep (linked_grants h.child)

end Crypto.Secp256k1.Sign.ARM64
