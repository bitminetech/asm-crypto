import Proofs.KzgVerifyCellKzgProofBatch.ARMRowCounter
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchAccepted

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

variable {c : Context} {s : State} {keys : Array KZGCommitment} {key : KZGCommitment} {n : Nat}

theorem Misses.row_eq (h : Misses c keys key s n) : row (seek s n) = row s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := h n (Nat.lt_succ_self n)
    exact a.effect.2.2.2.2.trans (ih (fun i lt => h i (by omega)))

theorem Select.row_eq (h : Select c keys key s) : row (selected keys key s) = row s := by
  dsimp only [Select,selected] at *
  split
  · rename_i eq
    rw [if_pos eq] at h
    exact h.1.effect.2.2.2.2
  · rename_i ne
    rw [if_neg ne] at h
    exact h.effect.2.2.2.2

theorem Resolve.row_eq (h : Resolve c keys key s) :
    row (resolved keys key s) = row s := by
  exact h.start.publish.2.2.2.2.trans h.pick.row_eq

theorem Accepted.row_eq (h : Accepted c keys key s) :
    row (accepted keys key s) = row s := by
  have w := h.search.run.walk
  have passedRow : row (passed s) = row s := (Rows.gate_frame .commitments s).2.2.2.1
  have rowLast := w.last.row_eq
  exact rowLast.trans (w.before.row_eq.trans
    (h.search.start.reset_effect.2.2.2.2.trans passedRow))

#print axioms Accepted.row_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
