import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentDone

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows.Counter
open Blocks (Context)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points)
open Crypto.X86_64 (byteView_write64)
open VerifyBlobKzgProofBatch.StackSlots (other)

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu} {p : Prefix} {i : Nat} {k : Counter}

def nextIndex (k : Counter) (i : Nat) := match k with
  | .restart _ => 0
  | .increment _ => i + 1

theorem At.changes (h : At c k s) (st : RowState l v t p i s) :
    Layout.StackOnly (stack t) (byteView s.mem) (byteView (k.out s).mem) ∧
    Table.State l v (stack t) p (byteView (k.out s).mem) := by
  rw [h.effect.2.2.1,addr,st.bind.sp,byteView_write64]
  exact ⟨st.table.room.localWrite _ 104#64 _ (by decide),st.table.stack 104#64 _ (.inr rfl)⟩

theorem At.state (h : At c k s) (st : RowState l v t p i s) :
    RowState l v t p (k.nextIndex i) (k.out s) := by
  have data := (h.changes st).2
  obtain ⟨_,⟨sp,_,keys,_,cells,proofs,_,_⟩,mem,value⟩ := h.effect
  refine ⟨data,⟨sp.trans st.bind.sp,keys.trans st.bind.keys,cells.trans st.bind.cells,
    proofs.trans st.bind.proofs,data.slots.pointers,data.slots.count⟩,?_,?_⟩
  · rw [value]
    cases k with
    | restart _ => rfl
    | increment _ => rw [Counter.value,st.idx,nextIndex,BitVec.ofNat_add]; rfl
  · have eq : count (k.out s) = count s := by
      rw [count,sp,mem,addr,count,byteView_read64,byteView_write64,byteView_read64]
      exact other _ _ _ _ _ (by decide +kernel)
    exact (congrArg BitVec.toNat eq).trans st.size

theorem At.points (h : At c k s) (st : RowState l v t p i s)
    (held : Points l v p (byteView s.mem)) : Points l v p (byteView (k.out s).mem) :=
  held.stack st.table.room st.table.stored.valid.count (h.changes st).1

theorem At.cursor (h : At c k s) (st : RowState l v t p i s)
    (bound : k.nextIndex i ≤ v.commitments.size)
    (dest : canonical (c.base + BitVec.ofNat 64 (site k.loop).stop) = true)
    (a : TestAllowed c (stack t) k.loop) :
    Cursor c k.loop (k.nextIndex i) v.commitments.size (k.out s) := by
  have n := h.state st
  have lt := lt_of_le_of_lt bound (st.size ▸ (count s).isLt)
  have eq : (index (k.out s)).toNat = k.nextIndex i := by
    rw [n.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  obtain ⟨pc,keep,_⟩ := h.effect
  have live := keep.2.2.2.2.2.2.2.trans h.live
  refine ⟨pc,h.path.keeps_code c.text h.image,eq,n.size,live,?_,a.grants pc n.bind.sp live dest⟩
  rw [pc,(site k.loop).exit]
  exact dest

#print axioms At.changes
#print axioms At.state
#print axioms At.points
#print axioms At.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows.Counter
