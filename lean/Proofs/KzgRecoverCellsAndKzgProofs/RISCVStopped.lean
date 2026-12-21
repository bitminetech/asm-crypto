import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
variable {l : Layout} {v : Input} {s t : CPU} {c : Context}

def Stopped (s t : CPU) (v : Input) : Prop :=
  let m := stackMemory s
  reference v = (t.reg 10,none) ∧
  t.reg 2 = s.reg 2 ∧ t.pc = m.read64 (s.reg 2 - 112#64) &&& ~~~(1#64) ∧
  Layout.StackOnly (Entrance.stack s) s.mem t.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
    m.read64 (reservedStack s (locals .recover) + savedOffset (locals .recover) slot)

attribute [local irreducible] pending

theorem Start.stopped (h : Start c l v s) (small : v.capacity < required 0) :
    Stopped s (shortRun .recover s) v := by
  obtain ⟨_,answer,top,ret,mem,regs⟩ := h.entry.short small
  refine ⟨answer,top,ret,?_,regs⟩
  rw [mem]
  exact saved h.entry.space.room


theorem Reach.stopped (h : Reach c l v s) (r : Rejected v (pending s) t) : Stopped s t v := by
  obtain ⟨_,_,_,mem⟩ := h.entry.checked h.enough
  obtain ⟨answer,top,ret,mt,regs⟩ := r
  rw [h.stack] at top ret
  rw [mem] at ret mt regs
  have frame : (Entrance.stack s).body + BitVec.ofNat 64 (locals .recover) = s.reg 2 - 112#64 := by
    change s.reg 2 - 128#64 + 16#64 = _
    bv_omega
  rw [frame] at ret
  refine ⟨answer,?_,ret,?_,?_⟩
  · exact top.trans (BitVec.sub_add_cancel _ _)
  · rw [mt]
    exact saved h.entry.space.room
  · intro slot hit
    rw [regs slot hit,frameSlotAddress]
    have eq : (pending s).reg 2#5 = reservedStack s (locals .recover) := h.stack
    rw [eq]

#print axioms Start.stopped
#print axioms Reach.stopped
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
