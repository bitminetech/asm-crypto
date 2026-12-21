import Proofs.KzgVerifyCellKzgProofBatch.Frame
import Proofs.KzgVerifyCellKzgProofBatch.X86Reject
import Proofs.KzgBatchImages.X86ShortReturn
import Proofs.BlsKeyValidatePoint.X86Parser
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Kzg.BatchImages.X86_64
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (callerStack)

def stack (s : Cpu) : Stack := ⟨s.regs.get .rsp,248,8,3688⟩

structure Entry (l : Layout) (v : Input) (s : Cpu) : Prop where
  space : l.Space v (stack s)
  data : l.Contents v (byteView s.mem)
  settings : s.regs.get .rdi = l.settings
  keys : s.regs.get .rsi = l.commitments.area.base
  indices : s.regs.get .rdx = l.indices.area.base
  cells : s.regs.get .rcx = l.cells.area.base
  proofs : s.regs.get .r8 = l.proofs.area.base
  work : s.regs.get .r9 = l.work
  result : s.mem.readSize .q (s.regs.get .rsp + 8) = l.result
  live : s.ms = none
  target : canonical (s.rip + 2345#64) = true
  jump : canonical (s.rip + 2327#64) = true
  link : canonical ((stackMemory .cell s).readSize .q (s.regs.get .rsp)) = true

variable {l : Layout} {v : Input} {s : Cpu}

theorem split (fit : (stack s).fits) : Caller.Split (stack s) 200 48 :=
  Caller.splitFrame fit rfl

theorem saved (fit : (stack s).fits) :
    Layout.StackOnly (stack s) (byteView s.mem) (byteView (pushedMemory s 6)) := by
  apply Layout.StackOnly.of_region (split fit).savedValid (split fit).savedIn
  intro q away
  have eq := frame_saved_outside .entry s q away
  rw [frame_saved_memory] at eq
  exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells eq

theorem body (s : Cpu) : callerStack s (locals .cell) = (stack s).body := by
  change s.regs.get .rsp - 48#64 - 200#64 = s.regs.get .rsp - 248#64
  bv_omega

theorem spilled (fit : (stack s).fits) :
    Layout.StackOnly (stack s) (byteView s.mem) (byteView (stackMemory .cell s)) := by
  simp only [stackMemory,byteView_write64,body]
  apply (saved fit).trans
  apply Layout.StackOnly.of_region (split fit).localValid (split fit).localIn
  exact StackSlots.Preserved.write (p := (stack s).body) (size := 200)
    (fun _ _ => rfl) 112#64 _ (by decide)

theorem countSlot (s : Cpu) :
    (stackMemory .cell s).readSize .q ((stack s).body + 112) = listCount s := by
  simp only [stackMemory,byteView_read64,byteView_write64,body,StackSlots.same]

theorem Entry.contents (h : Entry l v s) : l.Contents v (byteView (stackMemory .cell s)) :=
  h.space.transport h.data (spilled h.space.room)

theorem Entry.count (h : Entry l v s) : (listCount s).toNat = v.commitments.size := by
  rw [listCount,h.keys,byteView_read64]
  exact (h.space.transport h.data (saved h.space.room)).commitments.countField

theorem Entry.fits (h : Entry l v s) : CountFits (listCount s) := by
  rw [CountFits,h.count]
  exact h.space.valid.commitments.extent

theorem Entry.cap (h : Entry l v s) : entryCap .cell s = v.capacity := by
  change ((stackMemory .cell s).readSize .q (s.regs.get .r9)).toNat = _
  rw [h.work,byteView_read64]
  exact h.contents.size

theorem Entry.short (h : Entry l v s) (small : v.capacity < required v.commitments.size) :
    Returned .cell s (reference v) :=
  cell_short_return s v h.live h.target h.jump h.link h.cap.symm h.count.symm h.fits small

#print axioms Entry.contents
#print axioms Entry.short
#print axioms countSlot
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
