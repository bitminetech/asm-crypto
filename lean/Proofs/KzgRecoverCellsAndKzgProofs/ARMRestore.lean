import Proofs.KzgRecoverCellsAndKzgProofs.ARMStopped
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance (savedLink)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word)
open Crypto.BlsMillerLoop (Unchanged)
variable {l : Layout} {v : Input} {s u : State}

structure Restored (u s : State) : Prop where
  top : s.sp = u.sp
  ret : s.pc = u.readReg64 .lr
  live : s.status = .Running
  saved : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = u.readReg64 (savedRegister i.val)

theorem Stopped.restore (h : Stopped u s v) : Restored u s := by
  obtain ⟨_,live,top,ret,_,saved⟩ := h
  refine ⟨top,?_,live,?_⟩
  · exact ret.trans (savedLink u)
  · intro i
    rw [saved]
    unfold frameMem
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem Stopped.unpublished (h : Stopped u s v) (e : Entry l v u) :
    Unchanged u.mem s.mem l.output ∧
    Unchanged u.mem s.mem l.out ∧
    Unchanged u.mem s.mem (l.scratch v) ∧
    ∀ i, Unchanged u.mem s.mem (l.source i) :=
  e.space.unpublished h.2.2.2.2.1

#print axioms Stopped.restore
#print axioms Stopped.unpublished
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
