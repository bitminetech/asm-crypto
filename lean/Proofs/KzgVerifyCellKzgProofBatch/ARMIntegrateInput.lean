import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args tested
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

theorem Visit.inputFrame (h : Visit c l v p y es u i s) :
    Layout.StackOnly (stack u) s.mem (entered c s).mem := by
  change Layout.StackOnly (stack u) s.mem (args (tested s)).mem
  rw [h.ready.2.1]
  exact h.cursor.bank.room.localWrite _ 104#64 _ (by decide)

theorem Visit.source (h : Visit c l v p y es u i s) :
    Accumulator.Source l v y es i (entered c s).mem := by
  have r := h.cursor.bank.room
  have same := (r.space.unpublished h.inputFrame).2.1
  have col (j : Nat) (lt : j < 10) := (Columns.usable r.space.valid r.ready j (by omega)).inside
  exact h.cursor.progress.toSource.move r (Nat.le_refl _)
    (fun q hit => same q (col 5 (by decide) q hit))
    (fun q hit => same q (col 7 (by decide) q hit))
    (fun _ _ lt q hit => same q (col 4 (by decide) q (Accumulator.row_inside r lt q hit)))

#print axioms Visit.inputFrame
#print axioms Visit.source
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
