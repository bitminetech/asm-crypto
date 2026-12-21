import Proofs.KzgVerifyCellKzgProofBatch.RISCVParseSaved
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCounterRows

import Proofs.KzgVerifyCellKzgProofBatch.CellValues

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
open Blocks (Context)
open Crypto.RISCV64 (CPU)
open Table (Prefix)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix} {i : Nat} {r : Rows}

theorem RowState.preserve
    (h : RowState l v t p i s) (keep : Arrays.Keep s u)
    (tab : Table.State l v (stack t) p u.mem)
    (idx : u.reg 25 = s.reg 25) :
    RowState l v t p i u := by
  obtain ⟨sp,_,keys,_,cells,proofs,_,_,n⟩ := keep
  refine ⟨tab,⟨sp.trans h.bind.sp,keys.trans h.bind.keys,cells.trans h.bind.cells,
    proofs.trans h.bind.proofs,tab.slots.pointers,tab.slots.count⟩,?_,?_⟩
  · exact idx.trans h.idx
  · exact (congrArg BitVec.toNat n).trans h.size

theorem RowState.gate (h : RowState l v t p i s) (r : Rows) :
    RowState l v t p i (gated r s) := by
  obtain ⟨keep,mem,rest⟩ := gate_frame r s
  apply h.preserve keep
  · rw [mem]
    exact h.table
  · exact rest.2.1

#print axioms RowState.preserve
#print axioms RowState.gate
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {k m : Nat}

theorem Start.state {p : Table.Prefix} (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : CPU} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events)
    (st : RowState l v u p k s) : RowState l v u p k z := by
  have frame := h.impact ok lt site done
  have keep := h.saved ok lt site done
  have valid := CellRow.make_valid h.space.valid ok lt
  exact st.preserve keep.1 (frame.state st.table valid) keep.2

#print axioms Start.state
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse
