import Proofs.KzgRecoverCellsAndKzgProofs.X86Stopped
import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open Crypto.X86_64 (byteView savedReg)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_word)
open Crypto.BlsMillerLoop (Unchanged)
variable {l : Layout} {v : Input} {s u : Cpu}

structure Restored (u s : Cpu) : Prop where
  top : s.regs.get .rsp = u.regs.get .rsp + 8#64
  ret : s.rip = u.mem.readSize .q (u.regs.get .rsp)
  live : s.ms = none
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = u.regs.get (savedReg i)

private theorem topWord (u : Cpu) :
    (stackMemory .recover u).readSize .q (u.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp) := by
  simp only [stackMemory]
  exact Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance.savedLink u

private theorem slotWord (u : Cpu) (i : Fin 6) :
    (stackMemory .recover u).readSize .q
      (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = u.regs.get (savedReg i) := by
  simp only [stackMemory]
  rw [← frame_saved_memory .entry]
  exact frame_saved_word .entry u i

theorem Stopped.restore (h : Stopped u s v) : Restored u s := by
  obtain ⟨_,live,top,ret,_,saved⟩ := h
  refine ⟨top,?_,live,?_⟩
  · exact ret.trans (topWord u)
  · exact fun i => (saved i).trans (slotWord u i)

theorem Stopped.unpublished (h : Stopped u s v) (e : Entry l v u) :
    Unchanged (byteView u.mem) (byteView s.mem) l.output ∧
    Unchanged (byteView u.mem) (byteView s.mem) l.out ∧
    Unchanged (byteView u.mem) (byteView s.mem) (l.scratch v) ∧
    ∀ i, Unchanged (byteView u.mem) (byteView s.mem) (l.source i) :=
  e.space.unpublished h.2.2.2.2.1

#print axioms Stopped.restore
#print axioms Stopped.unpublished
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
