import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeFrame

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

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)

attribute [local irreducible] launch cpu

def Text (j : Delivery image h outer) :=
  ∀ i < (Calls.program .verify c.base).code.length,
    let q := c.base + BitVec.ofNat 64 i
    outer.protected q ∧ ¬j.child.body.scope.exclusive q

theorem Segment.installed (seg : Segment j xs log out) (text : j.Text) :
    Blocks.Installed c out := by
  have start := Blocks.keep seg.setup h.path.done.image
  apply codeLoaded_of_cells start
  exact fun i hi => seg.keeps _ (text i hi).1 (text i hi).2

theorem Segment.bindings (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Rows.Bindings l v u out p.keys.size := by
  have b := h.path.done.state.bind
  obtain ⟨stackEq,_,keys,_,cells,proofs,_⟩ := seg.saved
  refine ⟨stackEq.trans b.sp,keys.trans b.keys,cells.trans b.cells,proofs.trans b.proofs,?_,?_⟩
  · intro i
    exact (seg.slot held (8 * i.val) (by omega)).trans (b.columns i)
  · exact (seg.slot held 88 (by decide)).trans b.kept

theorem Segment.gate (seg : Segment j xs log out) (text : j.Text) :
    Powers.Gate c v.commitments.size out := by
  refine ⟨seg.returned.2,seg.installed text,seg.returned.1,?_,seg.result.live⟩
  exact (congrArg BitVec.toNat seg.saved.2.2.2.2.2.2.2.2.1).trans h.path.done.state.size

#print axioms Segment.installed
#print axioms Segment.bindings
#print axioms Segment.gate
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
