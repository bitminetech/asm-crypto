import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCellBegin

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : CPU}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List (List Crypto.RISCV64.Access)}


open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (stackRegion)


abbrev Kept (u s t : CPU) :=
  Unchanged s.mem t.mem (stackRegion (stack u).sp 112)

theorem initKept (u s : CPU) : Kept u s (first s) := fun _ _ => rfl

theorem againKept (u s : CPU) : Kept u s (again s) := by
  rw [again,Rows.advance s]
  exact fun _ _ => rfl

theorem Here.testKept (h : Here c l v u ys s) : Kept u s (tested s) := by
  have eq := (h.row.test h.data.rows.size h.pc).2.1
  unfold Kept
  rw [eq]
  exact Unchanged.refl _ _

theorem Visit.kept (h : Visit c l v u ys s xs args body z) : Kept u s (gated z) := by
  have room := h.invoke.here.row.table.room
  have impact := h.invoke.start.impact room.ready h.invoke.lt h.invoke.site h.result
  have localEq := impact.localFrame room.space h.invoke.valid
  unfold Kept
  rw [h.row.gate.2]
  exact h.invoke.here.testKept.trans (localEq.sub (Entrance.split room.space.room).savedLocal)

#print axioms initKept
#print axioms againKept
#print axioms Here.testKept
#print axioms Visit.kept
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
