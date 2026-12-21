import Proofs.KzgVerifyCellKzgProofBatch.X86PointGate

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
open Blocks (Context)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)

structure RowState (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (i : Nat) (s : Cpu) : Prop where
  table : Table.State l v (stack t) p (byteView s.mem)
  bind : Bindings l v t s p.keys.size
  idx : index s = BitVec.ofNat 64 i
  size : (count s).toNat = v.commitments.size

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix} {i : Nat} {r : Rows}

theorem RowState.beginRows (room : Table.Room l v (stack t))
    (data : l.Contents v (byteView s.mem)) (b : Bindings l v t s 0)
    (h : Cursor c .commitments 0 v.commitments.size s) : RowState l v t .empty 0 s := by
  refine ⟨⟨room,data,Table.Stored.empty _ _ _,b.columns,b.kept⟩,b,?_,h.size⟩
  rw [← h.current,BitVec.ofNat_toNat]
  simp

theorem RowState.test (h : RowState l v t p i s) (g : Cursor c r i v.commitments.size s) :
    RowState l v t p i (tested r s) ∧ (tested r s).regs.get .rax = BitVec.ofNat 64 i := by
  obtain ⟨b,idx⟩ := h.bind.guard g
  obtain ⟨⟨sp,_,keys,_,cells,proofs,_,_⟩,mem,_⟩ := g.frame
  refine ⟨⟨?_,b,?_,?_⟩,idx⟩
  · rw [mem]
    exact h.table
  · rw [index,addr,sp,mem]
    exact h.idx
  · rw [count,sp,mem]
    exact h.size

theorem RowState.frame {depth : Nat} {proof : Bool} {d : Nat}
    (h : RowState l v t p i s) (keep : Arrays.Keep s u)
    (change : Table.Impact (stack t) depth (PointRow.make l v proof i d) (byteView s.mem) (byteView u.mem))
    (valid : (PointRow.make l v proof i d).Valid) :
    RowState l v t p i u := by
  have tab := h.table.point change valid
  obtain ⟨sp,_,keys,_,cells,proofs,_,_⟩ := keep
  refine ⟨tab,⟨sp.trans h.bind.sp,keys.trans h.bind.keys,cells.trans h.bind.cells,
    proofs.trans h.bind.proofs,tab.slots.pointers,tab.slots.count⟩,?_,?_⟩
  · have eq := h.table.room.localWord (change.localFrame h.table.room.space valid.buffer.inside)
      104 (by decide)
    rw [← h.bind.sp,← byteView_read64,← byteView_read64] at eq
    rw [index,addr,sp]
    exact eq.trans h.idx
  · have eq := h.table.room.localWord (change.localFrame h.table.room.space valid.buffer.inside)
      112 (by decide)
    rw [← h.bind.sp,← byteView_read64,← byteView_read64] at eq
    rw [count,sp]
    exact (congrArg BitVec.toNat eq).trans h.size

#print axioms RowState.beginRows
#print axioms RowState.test
#print axioms RowState.frame
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
