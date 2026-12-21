import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeResult

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Job
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {j : Job image h} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

private theorem entered (z : CPU) (b : BitVec 64) : Arrays.Keep z (Calls.entered call b z) := by
  simp (config := {decide := true}) [Arrays.Keep,Calls.entered,CPU.put,CPU.reg]

attribute [local irreducible] launch cpu

theorem Segment.saved (seg : Segment j xs log out) : Arrays.Keep s out.1 := by
  have res := seg.body.result
  have regs := res.saved
  have stack := res.sp
  rw [j.machine] at regs stack
  have advance : Arrays.Keep s (launch c s) := by
    unfold launch
    exact h.path.effect.1.trans (entered (cpu s) c.base)
  refine advance.trans ?_
  exact ⟨stack,regs 2,regs 3,regs 4,regs 5,regs 6,regs 7,regs 8,regs 9⟩

#print axioms Segment.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Job
