import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeResult

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Job
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {j : Job image h} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.BatchImages.CellRoutine.X86_64

private theorem entered (z : Cpu) (b : BitVec 64) (i : Fin 6) :
    (Calls.entered call b z).regs.get (Crypto.X86_64.savedReg i) =
      z.regs.get (Crypto.X86_64.savedReg i) := by
  have ne : Crypto.X86_64.savedReg i ≠ .rsp := by revert i; decide +kernel
  simp [Calls.entered,X86.Regs.get_set_ne,Ne.symm ne]

attribute [local irreducible] launch cpu

theorem Segment.saved (seg : Segment j xs log out) : Arrays.Keep s out := by
  have res := seg.body.result
  have stack := res.stack
  rw [j.machine,h.path.fields.2.2.2.1,BitVec.sub_add_cancel] at stack
  have eq (i : Fin 6) : out.regs.get (Crypto.X86_64.savedReg i) =
      (cpu s).regs.get (Crypto.X86_64.savedReg i) := by
    rw [res.saved i,j.machine]
    unfold launch
    exact entered (cpu s) c.base i
  obtain ⟨_,b,p,j,k,l,m,_⟩ := h.path.effect.1
  exact ⟨stack,(eq 0).trans b,(eq 1).trans p,(eq 2).trans j,(eq 3).trans k,
    (eq 4).trans l,(eq 5).trans m,res.live.trans h.path.done.live.symm⟩

#print axioms Segment.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Job
