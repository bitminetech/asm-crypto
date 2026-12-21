import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeOuter

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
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
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

theorem Segment.returned (seg : Segment j xs log out) :
    out.1.reg 10#5 = 0 ∧ out.1.pc = c.base + 528#64 := by
  have ret := seg.result.value.pc
  rw [j.env.seen,j.machine] at ret
  exact ⟨seg.result.value.success,ret.trans h.path.fields.2.2.2.2⟩

theorem Segment.value (seg : Segment j xs log out) :
    encode (readLimbs out.1.mem (Transcript.field l v).base) =
      toLE 32 ((computeVerifyCellKzgProofBatchChallenge p.keys p.places
        (v.indices.map indexValue).toArray ys.toArray ps.toArray).val *
          2^256 % Crypto.Kzg.FrSub.modulus) := by
  have result := seg.result.value.value
  rw [j.env.seen,j.machine,j.args] at result
  rw [← h.content.challenge,← h.path.fields.2.2.1]
  simp only [Crypto.BlsFp6Mul.RISCV64.view_mem,readLimbs,Crypto.BlsFp6Mul.RISCV64.restricted_read64] at result
  exact result

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

private theorem entered (z : CPU) (b : BitVec 64) : Arrays.Keep z (Calls.entered call b z) := by
  simp (config := {decide := true}) [Arrays.Keep,Calls.entered,CPU.put,CPU.reg]

attribute [local irreducible] launch cpu

theorem Segment.saved (seg : Segment j xs log out) : Arrays.Keep s out.1 := by
  have res := seg.result.value
  have regs := res.saved
  have stack := res.sp
  rw [j.env.seen,j.machine] at regs stack
  have advance : Arrays.Keep s (launch c s) := by
    unfold launch
    exact h.path.effect.1.trans (entered (cpu s) c.base)
  refine advance.trans ?_
  exact ⟨stack,regs 2,regs 3,regs 4,regs 5,regs 6,regs 7,regs 8,regs 9⟩

theorem Segment.progress (seg : Segment j xs log out) :
    Crypto.Kzg.VerifyCellKzgProofBatch.Powers.Progress l v (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) 0 out.1.mem := by
  apply Crypto.Kzg.VerifyCellKzgProofBatch.Powers.start
  exact seg.value

#print axioms Segment.returned
#print axioms Segment.value
#print axioms Segment.saved
#print axioms Segment.progress
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
