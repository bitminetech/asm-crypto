import Proofs.KzgVerifyCellKzgProofBatch.LinearProofs
import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerDrive

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Powers (Execution)
open Crypto.BlsMillerLoop (Unchanged)

variable {t : State} {weights : List Crypto.ARM64.Imported.InstructionObservation}

theorem Segment.retained (seg : Segment j xs log out)
    (run : Execution c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) out weights t)
    (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have r := h.path.done.state.table.room
  intro q hit
  refine (run.outside q ?_ ?_).trans (seg.column i (by omega) held q hit)
  · exact fun bad => r.space.scratch q ⟨bad,
      (Columns.usable r.space.valid r.ready i (by omega)).inside q hit⟩
  · exact fun bad => Columns.separate r.space.valid r.ready lt (by decide) q ⟨hit,bad⟩

theorem Segment.inputs (seg : Segment j xs log out)
    (run : Execution c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) out weights t)
    (held : j.Held (Columns.area l v 3)) {a : Values}
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    Linear.Data .proofs l v a t.mem :=
  Linear.data h.path.done.state.table.room ok h.path.done.data
    (seg.retained run 3 (by decide) held) run.done.data

#print axioms Segment.retained
#print axioms Segment.inputs
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
