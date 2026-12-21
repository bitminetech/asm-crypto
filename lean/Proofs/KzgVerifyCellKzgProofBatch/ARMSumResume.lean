import Proofs.KzgVerifyCellKzgProofBatch.ARMSumBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located launch result

attribute [local irreducible] advance placed

theorem Back.outside (h : Back c l v p y u i s) :
    Layout.StackOnly (stack u) s.mem (advance s).mem := by
  rw [h.effect.2.2.1]
  exact fun _ _ => rfl

theorem Back.next (h : Back c l v p y u i s) :
    Cursor c l v p y u (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,Blocks.keep h.path h.image,h.bank.move keep ?_,?_,?_,h.nextIndex,
    keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.data
  · rw [mem];exact h.source

theorem Site.frame (h : Site c l v p y u i s) (grants : CopyAccess (result c s)) :
    Unchanged (result c s).mem (placed c s).mem (stack u).localFrame := by
  have info := h.visit.operands.dest h.bank.room h.visit.space.2.2
  intro q hit
  exact (h.stored grants).frame q (fun bad => h.bank.room.space.scratch q
    ⟨Stack.local_in h.bank.room.space.room q hit,info.2.1 q bad⟩)

theorem Site.back (h : Site c l v p y u i s) (grants : CopyAccess (result c s))
    (image : Installed c (placed c s)) :
    Back c l v p y u i (placed c s) := by
  have copy := h.copy_regs grants
  have bank := h.bank.move copy.1 (fun off small => h.bank.room.localWord (h.frame grants) off (by omega))
  refine ⟨copy.2.1,image,bank,h.advanced grants,h.source grants,?_,
    copy.1.2.2.2.2.2.2.2.2.2.trans h.effect.1.live⟩
  rw [copy.2.2]
  have bound := h.visit.fetch.lt.trans_eq bank.count.symm
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound.trans (BitVec.isLt _))]

#print axioms Back.outside
#print axioms Back.next
#print axioms Site.frame
#print axioms Site.back
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
