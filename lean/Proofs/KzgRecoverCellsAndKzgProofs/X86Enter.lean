import Proofs.KzgRecoverCellsAndKzgProofs.Frame
import Proofs.KzgRecoverCellsAndKzgProofs.X86Reject
import Proofs.KzgBatchImages.X86ShortReturn
import Proofs.BlsKeyValidatePoint.X86Parser
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Kzg.BatchImages.X86_64
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (callerStack)

def stack (s : Cpu) : Stack := ⟨s.regs.get .rsp,88,8,2352⟩

structure Entry (l : Layout) (v : Input) (s : Cpu) : Prop where
  space : l.Space v (stack s)
  data : l.Contents v (byteView s.mem)
  settings : s.regs.get .rdi = l.settings
  indices : s.regs.get .rsi = l.indices.area.base
  cells : s.regs.get .rdx = l.cells.area.base
  work : s.regs.get .rcx = l.work
  result : s.regs.get .r8 = l.result
  proofs : s.regs.get .r9 = l.proofs
  live : s.ms = none
  target : canonical (s.rip + 1354#64) = true
  link : canonical ((stackMemory .recover s).readSize .q (s.regs.get .rsp)) = true

variable {l : Layout} {v : Input} {s : Cpu}

theorem split (fit : (stack s).fits) : Caller.Split (stack s) 40 48 :=
  Caller.splitFrame fit rfl

theorem saved (fit : (stack s).fits) :
    Layout.StackOnly (stack s) (byteView s.mem) (byteView (pushedMemory s 6)) := by
  apply Layout.StackOnly.of_region (split fit).savedValid (split fit).savedIn
  intro q away
  have eq := frame_saved_outside .entry s q away
  rw [frame_saved_memory] at eq
  exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells eq

theorem body (s : Cpu) : callerStack s (locals .recover) = (stack s).body := by
  change s.regs.get .rsp - 48#64 - 40#64 = s.regs.get .rsp - 88#64
  bv_omega

theorem Entry.contents (h : Entry l v s) : l.Contents v (byteView (stackMemory .recover s)) :=
  h.space.transport h.data (saved h.space.room)

theorem Entry.cap (h : Entry l v s) : entryCap .recover s = v.capacity := by
  change ((stackMemory .recover s).readSize .q (s.regs.get .rcx)).toNat = _
  rw [h.work,byteView_read64]
  exact h.contents.size

theorem Entry.short (h : Entry l v s) (small : v.capacity < required 0) :
    Returned .recover s (reference v) :=
  recovery_short_return s v h.live h.target h.link h.cap.symm small

#print axioms Entry.contents
#print axioms Entry.short
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
