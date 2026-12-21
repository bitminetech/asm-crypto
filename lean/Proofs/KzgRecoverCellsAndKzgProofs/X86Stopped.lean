import Proofs.KzgRecoverCellsAndKzgProofs.X86Dispatch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch
variable {l : Layout} {v : Input} {s t : Cpu} {c : Context}

def Stopped (s t : Cpu) (v : Input) : Prop :=
  let m := stackMemory .recover s
  reference v = (t.regs.get .rax,none) ∧
  t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp + 8 ∧
  t.rip = m.readSize .q (s.regs.get .rsp) ∧ Layout.StackOnly (Entrance.stack s) (byteView s.mem) (byteView t.mem) ∧
  ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
    m.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

attribute [local irreducible] pending

theorem Start.stopped (h : Start c l v s) (small : v.capacity < required 0) :
    Stopped s (shortRun .recover s) v := by
  obtain ⟨_,answer,ok,top,ret,mem,regs⟩ := h.entry.short small
  refine ⟨answer,ok,top,ret,?_,regs⟩
  rw [mem]
  exact saved h.entry.space.room

theorem savedWord (s : Cpu) (i : Fin 6) :
    (spilled s).readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
    (stackMemory .recover s).readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  have addr : (Entrance.stack s).body = s.regs.get .rsp - 48#64 + (-40#64) := by
    change s.regs.get .rsp - 88#64 = _
    bv_omega
  rw [spilled,addr,byteView_read64,byteView_read64,byteView_write64]
  exact StackSlots.other _ _ _ _ _ ((by decide +kernel :
    ∀ j : Fin 6, ∀ k : Fin 8, 8 ≤ (BitVec.ofNat 64 (8 * (5 - j.val)) + BitVec.ofNat 64 k.val - (-40#64)).toNat) i)

theorem Reach.stopped (h : Reach c l v s) (r : Rejected v (pending s) t) : Stopped s t v := by
  obtain ⟨_,_,_,mem,_⟩ := h.entry.checked h.enough
  obtain ⟨answer,live,_,top,ret,mt,regs⟩ := r
  rw [h.stack] at top ret
  rw [mem] at ret mt regs
  have frame : (Entrance.stack s).body + locals .recover = s.regs.get .rsp - 48#64 := by
    change s.regs.get .rsp - 88#64 + 40#64 = _
    bv_omega
  rw [frame] at top ret
  rw [BitVec.sub_add_cancel,savedLink] at ret
  refine ⟨answer,live,?_,ret,?_,?_⟩
  · rw [top]
    bv_omega
  · rw [mt]
    exact savedCount h.entry.space.room
  · intro i
    rw [regs,h.stack,frame,savedWord]

#print axioms Start.stopped
#print axioms savedWord
#print axioms Reach.stopped
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
