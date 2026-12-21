import Proofs.KzgRecoverCellsAndKzgProofs.X86RowCounter

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Entrance (bank Registers)

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu} {k : Nat}

theorem Start.row (h : Start c l v u s k) (row : Row l v u k s)
    (lt : k < v.cells.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid row.table.room.ready lt) site) z events) :
    Row l v u k z := by
  have ok := row.table.room.ready
  have impact := h.impact ok lt site done
  obtain ⟨b,live⟩ := h.saved ok lt site done
  have same := impact.localFrame h.space (CellRow.make_valid h.space.valid ok lt)
  obtain ⟨n,j⟩ := row.localWords b same
  exact ⟨⟨row.table.parse lt impact,b.trans row.regs,(congrArg BitVec.toNat n).trans row.size,live⟩,
    j.trans row.current⟩

#print axioms Start.row
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse
