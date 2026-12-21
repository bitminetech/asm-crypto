import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerExecution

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

open Powers (AccessPlan Permit Supply Execution branch seeded)

structure Drive (j : Delivery image h outer) : Prop where
  text : j.Text
  held : j.Held (stack u).localFrame
  seed : ∀ {xs log out}, Segment j xs log out → 0 < v.commitments.size →
    Permit c l v (branch out)
  supply : ∀ {xs log out}, Segment j xs log out → 0 < v.commitments.size →
    Supply c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps)
      (seeded (branch out))

theorem Drive.plan (d : Drive j) (seg : Segment j xs log out) :
    AccessPlan c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) out :=
  ⟨⟨seg.gate d.text,seg.bank d.held,seg.progress⟩,
    d.seed seg,d.supply seg⟩

theorem Drive.paired {w t : State} {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {r : Delivery image g other}
    (d : Drive j) (e : Drive r) (same : stack u = stack w) :
    ∃ xs log a b weights m n, Segment j xs log a ∧ Segment r xs log b ∧
      xs.length = 22 ∧
      Execution c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) a weights m ∧
      Execution c l v w p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) b weights n := by
  have sp := h.path.done.state.bind.sp.trans
    ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.path.done.state.bind.sp.symm)
  obtain ⟨xs,log,a,b,left,right,len⟩ := Delivery.paired j r sp
  obtain ⟨weights,m,n,first,second⟩ := (d.plan left).paired (e.plan right) same
  exact ⟨xs,log,a,b,weights,m,n,left,right,len,first,second⟩

#print axioms Drive.plan
#print axioms Drive.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
