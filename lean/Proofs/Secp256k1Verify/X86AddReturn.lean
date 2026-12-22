import Proofs.Secp256k1Verify.X86PointKeep
import Proofs.Secp256k1Verify.X86AddPair
import Proofs.Secp256k1Verify.BufferUpdate

namespace Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (Region)
open X86
open Crypto.X86_64 (byteView byteView_write64)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000
attribute [local irreducible] pointEntry pointSetup pointEvents

theorem Combine.Path.back {base a s k q events t}
    (h : Combine.Path base a s k q events t) :
    PointReturn .combine base s t := by
  have c := h.before.access.called
  have p := h.before.access.setup
  constructor
  · exact h.result.returns.trans (c.link.trans (by rw [BitVec.add_assoc]))
  · rw [h.result.stack,c.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide)]
    bv_omega
  · exact h.result.running
  · exact congrArg (fun z => z.2.2.2.2.2) (h.child.keeps_platform.trans h.launch.keeps_platform)
  · exact (h.result.restored 1).trans ((c.saved .rbp (by decide)).trans (p.saved .rbp (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.restored 2).trans ((c.saved .r12 (by decide)).trans (p.saved .r12 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.restored 3).trans ((c.saved .r13 (by decide)).trans (p.saved .r13 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.restored 5).trans ((c.saved .r15 (by decide)).trans (p.saved .r15 (by decide) (by decide) (by decide) (by decide)))
  · exact (h.result.restored 0).trans ((c.saved .rbx (by decide)).trans (p.saved .rbx (by decide) (by decide) (by decide) (by decide)))

theorem Combine.Path.update {base a s k q events t} (h : Combine.Path base a s k q events t) :
    BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 384 96 := by
  have w := h.before.env.window.toSpace
  have call := h.before.access.called
  have prep := h.before.access.setup
  have sp : (pointEntry .combine s).regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  have oeq : PointAdd.X86_64.outputBuffer (pointEntry .combine s) = slotAt (s.regs.get .rsp) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdx (by decide)).trans (prep.product (by decide)))
  have feq : PointAdd.X86_64.reserved (pointEntry .combine s) = substack (s.regs.get .rsp) 8 560 := by
    rw [PointAdd.X86_64.reserved,sp]; rfl
  have out := h.outside
  rw [feq,oeq] at out
  apply BufferUpdate.child w (by decide) (link := 8) (bytes := 560) (by decide)
  intro p stack output ret
  have same : (byteView t.mem).cells p = (byteView (pointEntry .combine s).mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,out p stack output]
  rw [same,call.memory,prep.memory,byteView_write64,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  apply Crypto.ARM64.Imported.write64_cells_outside
  have fit := (w.stack 0 8 (by decide)).1
  rw [Space.link_slot] at fit ret
  exact Crypto.ARM64.Imported.caller_outside_delta _ fit p ret

end Crypto.Secp256k1.Verify.X86_64
