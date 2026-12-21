import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args located launch result

attribute [local irreducible] advance placed

theorem Back.outside (h : Back c l v p y u i s) :
    Layout.StackOnly (stack u) s.mem (advance s).mem := by
  rw [h.effect.2.2.1]
  exact fun _ _ => rfl

theorem Back.next (h : Back c l v p y u i s) :
    Cursor c l v p y u (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,Blocks.keep h.path h.image,h.bank.move keep ?_,?_,?_,h.nextIndex⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.data
  · rw [mem];exact h.source

theorem Site.frame (h : Site c l v p y u i s) :
    Unchanged (result c s).mem (placed c s).mem (stack u).localFrame := by
  have info := h.visit.operands.dest h.bank.room h.visit.space.2.2
  intro q hit
  exact (h.stored).frame q (fun bad => h.bank.room.space.scratch q
    ⟨Stack.local_in h.bank.room.space.room q hit,info.2.1 q bad⟩)

theorem Site.back (h : Site c l v p y u i s)
    (image : Installed c (placed c s)) :
    Back c l v p y u i (placed c s) := by
  have copy := h.copy_regs
  have bank := h.bank.move copy.1 (fun off small => h.bank.room.localWord (h.frame) off (by omega))
  refine ⟨copy.2.1,image,bank,h.advanced,h.source,?_⟩
  rw [copy.2.2]
  have bound := h.visit.fetch.lt.trans_eq bank.count.symm
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound.trans (BitVec.isLt _))]

#print axioms Back.outside
#print axioms Back.next
#print axioms Site.frame
#print axioms Site.back
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
