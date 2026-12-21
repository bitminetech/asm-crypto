import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStopped
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance (savedLink)
open Crypto.Poly1305.RISCV64 (execute frameSlotAddress savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_mem frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsMillerLoop (Unchanged)
variable {l : Layout} {v : Input} {s u : CPU}

structure Restored (u s : CPU) : Prop where
  top : s.reg 2 = u.reg 2
  ret : s.pc = u.reg 1 &&& ~~~(1#64)
  saved : ∀ i : Fin 13, s.reg (frameSlot i.val).register = u.reg (frameSlot i.val).register

theorem Stopped.restore (h : Stopped u s v) : Restored u s := by
  obtain ⟨_,top,ret,_,saved⟩ := h
  refine ⟨top,?_,?_⟩
  · exact ret.trans (congrArg (· &&& ~~~(1#64)) (savedLink u))
  · intro i
    have eq := saved _ (frameSlot_mem i)
    rw [savedOffset,frameSlot_index,BitVec.ofNat_add,← BitVec.add_assoc] at eq
    have first : reservedStack u (locals .recover) + BitVec.ofNat 64 (locals .recover) =
        u.reg 2 - 112#64 := by
      change u.reg 2 - 128#64 + 16#64 = _
      bv_omega
    rw [first] at eq
    refine eq.trans ?_
    unfold stackMemory
    exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem Stopped.unpublished (h : Stopped u s v) (e : Entry l v u) :
    Unchanged u.mem s.mem l.output ∧
    Unchanged u.mem s.mem l.out ∧
    Unchanged u.mem s.mem (l.scratch v) ∧
    ∀ i, Unchanged u.mem s.mem (l.source i) :=
  e.space.unpublished h.2.2.2.1

#print axioms Stopped.restore
#print axioms Stopped.unpublished
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
