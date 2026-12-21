import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowCounter

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Parse

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Entrance (bank Registers)

variable {c : Context} {l : Layout} {v : Input} {u s : CPU} {k : Nat}

theorem Start.row (h : Start c l v u s k) (row : Row l v u k s)
    (lt : k < v.cells.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : CPU} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid row.table.room.ready lt) site) z events) :
    Row l v u k z := by
  have ok := row.table.room.ready
  have impact := h.impact ok lt site done
  obtain ⟨b,n,j⟩ := h.saved ok lt site done
  exact ⟨⟨row.table.parse lt impact,b.trans row.regs,(congrArg BitVec.toNat n).trans row.size⟩,
    j.trans row.current⟩

#print axioms Start.row
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Parse
