import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args tested
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

private theorem call_mem (c : Context) (z : CPU) :
    (launch c .interpolate z).mem = z.mem := by
  have eq (b : CellRoutine.Call) : (Calls.entered b c.base z).mem = z.mem := by
    simp (config := {decide := true}) [Calls.entered,CPU.put]
  exact eq _

private theorem enter_mem (c : Context) (s : CPU) :
    (entered c s).mem = (args (tested s)).mem :=
  call_mem c (args (tested s))

attribute [local irreducible] entered
theorem Visit.inputFrame (h : Visit c l v p y es u i s) :
    Layout.StackOnly (stack u) s.mem (entered c s).mem := by
  rw [enter_mem,h.ready.2.1]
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
