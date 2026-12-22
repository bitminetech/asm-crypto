import Proofs.Secp256k1Sign.X86PointReturn
import Proofs.Secp256k1Sign.BufferUpdate

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (Region)
open X86
open Crypto.X86_64 (byteView byteView_write64)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000
attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Multiply.Path.update {os base a s k events t} (h : Multiply.Path os base a s k events t) :
    BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 616 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry os true s).regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  have oeq : PointMul.X86_64.output (pointEntry os true s) = slotAt (s.regs.get .rsp) 616 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdx (by decide)).trans (prep.product rfl))
  have feq : PointMul.X86_64.frame (pointEntry os true s) = substack (s.regs.get .rsp) 8 912 := by
    rw [PointMul.X86_64.frame,sp]; rfl
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 8) (bytes := 912) (by decide)
  intro p stack output ret
  have same : (byteView t.mem).cells p = (byteView (pointEntry os true s).mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,out p stack output]
  rw [same,call.memory,prep.memory,byteView_write64,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  apply Crypto.ARM64.Imported.write64_cells_outside
  have fit := (w.stack 0 8 (by decide)).1
  rw [Space.link_slot] at fit ret
  exact Crypto.ARM64.Imported.caller_outside_delta _ fit p ret

theorem Affine.Path.update {os base a s q events t} (h : Affine.Path os base a s q events t) :
    BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 712 64 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry os false s).regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  have oeq : PointAffine.X86_64.outputBuffer (pointEntry os false s) = slotAt (s.regs.get .rsp) 712 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved .rsi (by decide)).trans prep.second)
  have feq : PointAffine.X86_64.stackBuffer (pointEntry os false s) = substack (s.regs.get .rsp) 8 336 := by
    rw [PointAffine.X86_64.stackBuffer,sp]; rfl
  have out := h.result.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 8) (bytes := 336) (by decide)
  intro p stack output ret
  have same : (byteView t.mem).cells p = (byteView (pointEntry os false s).mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,out p stack output]
  rw [same,call.memory,prep.memory,byteView_write64,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  apply Crypto.ARM64.Imported.write64_cells_outside
  have fit := (w.stack 0 8 (by decide)).1
  rw [Space.link_slot] at fit ret
  exact Crypto.ARM64.Imported.caller_outside_delta _ fit p ret

end Crypto.Secp256k1.Sign.X86_64
