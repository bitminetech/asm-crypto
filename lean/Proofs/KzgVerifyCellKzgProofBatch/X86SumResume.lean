import Proofs.KzgVerifyCellKzgProofBatch.X86SumBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

attribute [local irreducible] advance placed

theorem Back.outside (h : Back c l v p y u i s) :
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (advance s).mem) := by
  rw [h.effect.2.2.1,Crypto.X86_64.byteView_write64,Rows.addr,h.bank.sp]
  exact h.bank.room.localWrite _ 104#64 _ (by decide)

theorem Back.next (h : Back c l v p y u i s) :
    Cursor c l v p y u (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,h.path.keeps_code c.text h.image,h.bank.move keep ?_,?_,?_,h.nextIndex,
    keep.2.2.2.2.2.2.2.trans h.live⟩
  · intro off small
    rw [mem,Crypto.X86_64.byteView_write64,Rows.addr,h.bank.sp]
    apply VerifyBlobKzgProofBatch.StackSlots.other _ _ 104#64
    intro j
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · apply h.data.keep h.bank.room
    have col := Columns.usable h.bank.room.space.valid h.bank.room.ready 6 (by decide)
    exact fun q hit => h.outside q (fun bad => h.bank.room.space.scratch q ⟨bad,col.inside q hit⟩)
  · exact h.source.keep h.bank.room h.data.batch (fun q free _ => h.outside q free)

theorem Site.frame (h : Site c l v p y u i s) :
    Unchanged (byteView (result c s).mem) (byteView (placed c s).mem) (stack u).localFrame := by
  have info := h.visit.operands.dest h.bank.room h.visit.space.2.2
  intro q hit
  exact (h.stored).frame q (fun bad => h.bank.room.space.scratch q
    ⟨Stack.local_in h.bank.room.space.room q hit,info.2.1 q bad⟩)

theorem Site.back (h : Site c l v p y u i s)
    (image : Installed c (placed c s))
    (target : canonical (c.base + 1020#64) = true) (rights : Grants c .back (placed c s)) :
    Back c l v p y u i (placed c s) := by
  have copy := h.copy_regs
  have bank := h.bank.move copy.1 (fun off small => h.bank.room.localWord (h.frame) off (by omega))
  refine ⟨copy.2,image,bank,h.advanced,h.source,?_,
    copy.1.2.2.2.2.2.2.2.trans h.effect.1.live,target,rights⟩
  have idx : Rows.index (placed c s) = Rows.index (result c s) := by
    rw [Rows.index,Rows.index,Rows.addr,Rows.addr,bank.sp,h.bank.sp,byteView_read64,byteView_read64]
    exact h.bank.room.localWord h.frame 104 (by decide)
  rw [idx,h.index]
  have bound := h.visit.fetch.lt.trans_eq bank.count.symm
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound.trans (BitVec.isLt _))]

#print axioms Back.outside
#print axioms Back.next
#print axioms Site.frame
#print axioms Site.back
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
