import Proofs.KzgRecoverCellsAndKzgProofs.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
variable {l : Layout} {v : Input} {s t : State} {c : Context}

def Stopped (s t : State) (v : Input) : Prop :=
  let m := frameMem s 96
  reference v = (t.readReg64 .x0,none) ∧
  t.status = .Running ∧ t.sp = s.sp ∧ t.pc = m.read64 (s.sp - 96#64 + 8) ∧
  Layout.StackOnly (Entrance.stack s) s.mem t.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    m.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))

attribute [local irreducible] pending

theorem Start.stopped (h : Start c l v s) (small : v.capacity < required 0) (live : s.status = .Running) :
    Stopped s (shortRun .recover s) v := by
  obtain ⟨_,answer,ok,top,ret,mem,regs⟩ := h.entry.short small
  refine ⟨answer,ok.trans live,top,ret,?_,regs⟩
  rw [mem]
  exact saved h.entry.space.room


theorem Reach.stopped (h : Reach c l v s) (r : Rejected v (pending s) t) : Stopped s t v := by
  obtain ⟨_,_,_,mem⟩ := h.entry.checked h.enough
  obtain ⟨answer,live,top,ret,mt,regs⟩ := r
  rw [h.stack] at top ret
  rw [mem] at ret mt regs
  rw [h.stack] at regs
  have live' : (pending s).status = .Running := by unfold pending; exact h.advance
  refine ⟨answer,live.trans live',?_,ret,?_,regs⟩
  · exact top.trans (BitVec.sub_add_cancel _ _)
  · rw [mt]
    exact saved h.entry.space.room

#print axioms Start.stopped
#print axioms Reach.stopped
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
