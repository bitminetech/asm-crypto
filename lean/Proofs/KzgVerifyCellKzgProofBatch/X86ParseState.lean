import Proofs.KzgVerifyCellKzgProofBatch.X86ParseSaved
import Proofs.KzgVerifyCellKzgProofBatch.X86CounterRows

import Proofs.KzgVerifyCellKzgProofBatch.CellValues

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
open Blocks (Context)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix} {i : Nat} {r : Rows}

theorem RowState.preserve
    (h : RowState l v t p i s) (keep : Arrays.Keep s u)
    (tab : Table.State l v (stack t) p (byteView u.mem))
    (frame : Crypto.BlsMillerLoop.Unchanged (byteView s.mem) (byteView u.mem) (stack t).localFrame) :
    RowState l v t p i u := by
  obtain ⟨sp,_,keys,_,cells,proofs,_,_⟩ := keep
  refine ⟨tab,⟨sp.trans h.bind.sp,keys.trans h.bind.keys,cells.trans h.bind.cells,
    proofs.trans h.bind.proofs,tab.slots.pointers,tab.slots.count⟩,?_,?_⟩
  · have eq := h.table.room.localWord frame
      104 (by decide)
    rw [← h.bind.sp,← byteView_read64,← byteView_read64] at eq
    rw [index,addr,sp]
    exact eq.trans h.idx
  · have eq := h.table.room.localWord frame
      112 (by decide)
    rw [← h.bind.sp,← byteView_read64,← byteView_read64] at eq
    rw [count,sp]
    exact (congrArg BitVec.toNat eq).trans h.size

theorem RowState.gate (h : RowState l v t p i s) (r : Rows) :
    RowState l v t p i (gated r s) := by
  obtain ⟨keep,mem,rest⟩ := gate_frame r s
  apply h.preserve keep
  · rw [mem]
    exact h.table
  · rw [mem]
    exact fun _ _ => rfl

#print axioms RowState.preserve
#print axioms RowState.gate
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {k m : Nat}

theorem Start.state {p : Table.Prefix} (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events)
    (st : RowState l v u p k s) : RowState l v u p k z := by
  have frame := h.impact ok lt site done
  have keep := h.saved ok lt site done
  have valid := CellRow.make_valid h.space.valid ok lt
  exact st.preserve keep (frame.state st.table valid) (frame.localFrame h.space valid)

#print axioms Start.state
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse
