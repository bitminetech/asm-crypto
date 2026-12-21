import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCellKept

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
open Entrance.Ascending (Ordered)

attribute [local irreducible] first tested again gated following

theorem Step.kept {r : Trace} {value} (h : Step c l v u ys s r value z) : Kept u s z := by
  cases h with
  | bad visit _ _ _ _ => exact visit.kept
  | more visit _ _ =>
    rw [following]
    exact visit.kept.trans (againKept _ _)

theorem reached {rs} (h : Reach c l v u s rs ys z) : Kept u s z := by
  induction h with
  | start _ => exact Unchanged.refl _ _
  | append _ run _ ih => exact Unchanged.trans ih (Step.kept run)

theorem preserved {j res} (h : Run c l v u s j res z) : Kept u s z := by
  cases h with
  | complete prev _ exit =>
    obtain ⟨_,rfl⟩ := exit
    exact Unchanged.trans (reached prev) (Here.testKept prev.here)
  | error prev run => exact Unchanged.trans (reached prev) (Step.kept run)

theorem Segment.kept {j res} (h : Segment c l v u s xs j res z) :
    Kept u s z :=
  Unchanged.trans (initKept _ _) (preserved h.run)

#print axioms Step.kept
#print axioms reached
#print axioms preserved
#print axioms Segment.kept
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
