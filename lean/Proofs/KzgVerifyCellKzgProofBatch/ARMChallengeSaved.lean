import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeResult

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Job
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
  {h : Invocation c l v u p ys ps es s} {j : Job image h} {env : j.child.Environment} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Crypto.Kzg.BatchImages.CellRoutine.ARM64

private theorem entered (z : State) (b : BitVec 64) : Arrays.Keep z (Calls.entered call b z) := by
  simp (config := {decide := true}) [Arrays.Keep,Calls.entered,State.writeReg64,State.readReg64,
    State.setPC,Arm64.RegFile.read,Arm64.RegFile.write]

attribute [local irreducible] launch cpu

theorem Segment.saved (seg : Segment j env xs log out) : Arrays.Keep s out := by
  have res := seg.body.result
  have nv := res.abi.nonvolatile
  have stack := res.abi.stack
  rw [j.machine] at nv stack
  have advance : Arrays.Keep s (launch c s) := by
    unfold launch
    exact h.path.effect.1.trans (entered (cpu s) c.base)
  refine advance.trans ?_
  exact ⟨stack,congrFun nv 1,congrFun nv 2,congrFun nv 3,congrFun nv 4,
    congrFun nv 5,congrFun nv 6,congrFun nv 7,congrFun nv 8,
    res.live.trans (advance.2.2.2.2.2.2.2.2.2.trans h.path.done.live).symm⟩

#print axioms Segment.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Job
