import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentDone

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows.Counter
open Blocks (Context)
open Arm64 (State)
open Table (Prefix Points)


variable {c : Context} {l : Layout} {v : Input} {s t : State} {p : Prefix} {i : Nat} {k : Counter}

def nextIndex (k : Counter) (i : Nat) := match k with
  | .restart _ => 0
  | .increment _ => i + 1

theorem At.changes (h : At c k s) (st : RowState l v t p i s) :
    Layout.StackOnly (stack t) s.mem (k.out s).mem ∧
    Table.State l v (stack t) p (k.out s).mem := by
  rw [h.effect.2.2.1]
  exact ⟨fun _ _ => rfl,st.table⟩

theorem At.state (h : At c k s) (st : RowState l v t p i s) :
    RowState l v t p (k.nextIndex i) (k.out s) := by
  have data := (h.changes st).2
  obtain ⟨_,⟨sp,_,keys,_,cells,proofs,_,_,n,_⟩,mem,value⟩ := h.effect
  refine ⟨data,⟨sp.trans st.bind.sp,keys.trans st.bind.keys,cells.trans st.bind.cells,
    proofs.trans st.bind.proofs,data.slots.pointers,data.slots.count⟩,?_,?_⟩
  · rw [value]
    cases k with
    | restart _ => rfl
    | increment _ => rw [Counter.value,st.idx,nextIndex,BitVec.ofNat_add]; rfl
  · exact (congrArg BitVec.toNat n).trans st.size

theorem At.points (h : At c k s) (st : RowState l v t p i s)
    (held : Points l v p s.mem) : Points l v p (k.out s).mem :=
  held.stack st.table.room st.table.stored.valid.count (h.changes st).1

theorem At.cursor (h : At c k s) (st : RowState l v t p i s)
    (bound : k.nextIndex i ≤ v.commitments.size) :
    Cursor c k.loop (k.nextIndex i) v.commitments.size (k.out s) := by
  have n := h.state st
  have lt := lt_of_le_of_lt bound (st.size ▸ (s.readReg64 .x26).isLt)
  have eq : ((k.out s).readReg64 .x27).toNat = k.nextIndex i := by
    rw [n.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  obtain ⟨pc,keep,_⟩ := h.effect
  have live := keep.2.2.2.2.2.2.2.2.2.trans h.live
  exact ⟨pc,Blocks.keep h.path h.image,eq,n.size,live⟩

#print axioms At.changes
#print axioms At.state
#print axioms At.points
#print axioms At.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows.Counter
