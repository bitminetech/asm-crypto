import Proofs.KzgVerifyCellKzgProofBatch.ARMPointGate

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
open Blocks (Context)
open Arm64 (State)
open Table (Prefix)

structure RowState (l : Layout) (v : Input) (t : State) (p : Prefix) (i : Nat) (s : State) : Prop where
  table : Table.State l v (stack t) p s.mem
  bind : Bindings l v t s p.keys.size
  idx : s.readReg64 .x27 = BitVec.ofNat 64 i
  size : (s.readReg64 .x26).toNat = v.commitments.size

variable {c : Context} {l : Layout} {v : Input} {s t u : State} {p : Prefix} {i : Nat} {r : Rows}

theorem RowState.beginRows (room : Table.Room l v (stack t))
    (data : l.Contents v s.mem) (b : Bindings l v t s 0)
    (h : Cursor c .commitments 0 v.commitments.size s) : RowState l v t .empty 0 s := by
  refine ⟨⟨room,data,Table.Stored.empty _ _ _,b.columns,b.kept⟩,b,?_,h.size⟩
  rw [← h.current,BitVec.ofNat_toNat]
  simp

theorem RowState.test (h : RowState l v t p i s) (g : Cursor c r i v.commitments.size s) :
    RowState l v t p i (tested r s) ∧ (tested r s).readReg64 .x27 = BitVec.ofNat 64 i := by
  obtain ⟨b,idx⟩ := h.bind.guard g
  obtain ⟨⟨sp,_,keys,_,cells,proofs,_,_,n,_⟩,mem,_⟩ := g.frame
  refine ⟨⟨?_,b,idx,?_⟩,idx⟩
  · rw [mem]
    exact h.table
  · exact (congrArg BitVec.toNat n).trans h.size

theorem RowState.frame {depth : Nat} {proof : Bool} {d : Nat}
    (h : RowState l v t p i s) (keep : Arrays.Keep s u)
    (change : Table.Impact (stack t) depth (PointRow.make l v proof i d) s.mem u.mem)
    (valid : (PointRow.make l v proof i d).Valid)
    (idx : u.readReg64 .x27 = s.readReg64 .x27) :
    RowState l v t p i u := by
  have tab := h.table.point change valid
  obtain ⟨sp,_,keys,_,cells,proofs,_,_,n,_⟩ := keep
  refine ⟨tab,⟨sp.trans h.bind.sp,keys.trans h.bind.keys,cells.trans h.bind.cells,
    proofs.trans h.bind.proofs,tab.slots.pointers,tab.slots.count⟩,?_,?_⟩
  · exact idx.trans h.idx
  · exact (congrArg BitVec.toNat n).trans h.size

#print axioms RowState.beginRows
#print axioms RowState.test
#print axioms RowState.frame
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
