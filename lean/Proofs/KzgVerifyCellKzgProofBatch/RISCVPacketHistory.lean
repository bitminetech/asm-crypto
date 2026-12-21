import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketPair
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

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : CPU}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.RISCV64 (instructionBound)

variable {totals setup callLog domain : Events} {z : CPU}

noncomputable def termCost (j : Delivery image h outer) (a : Values) :=
  28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size +
      (Clear.budget p.keys.size + 1) + Sum.length v.commitments.size +
      Combination.steps .commitments + instructionBound a.points.size + Expansion.budget + (1 + Shift.length v.commitments.size) +
      (Reset.budget + 1) + Integrate.loopCost v.commitments.size +
      Combination.steps .interpolant + instructionBound 64 +
      (9 + Scale.loopCost v.commitments.size) +
      Combination.steps .scaled + instructionBound v.commitments.size

inductive Calculated (j : Delivery image h outer) (rom : Rom) (a : Values) :
    Events → CPU → Prop where
  | mk {xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final t}
      (r : Terms j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final t) :
      Calculated j rom a
        (xs ++ log ++ powers ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rows ++ args ++ resultLog ++ weights ++ layout ++ final) t

variable {history : Events}

theorem Calculated.bound (r : Calculated j rom a history t) :
    history.length ≤ termCost j a := by
  cases r with
  | mk d => exact d.bound

theorem Calculated.inputs (r : Calculated j rom a history t) (plan : ScalePlan j rom a) :
    Packing.Inputs l v a u t := by
  cases r with
  | mk d => exact ⟨d.bank.room,d.points,d.settings plan⟩

theorem Calculated.outside (r : Calculated j rom a history t)
    {area : Crypto.Baseline.Region} (held : j.Held area)
    (q : Crypto.Baseline.Address) (hit : area.Contains q)
    (free : ¬(stack u).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  cases r with
  | mk d => exact d.outside held q hit free away

theorem ScalePlan.calculated {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : ScalePlan j rom a) (e : ScalePlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ history m n, Calculated j rom a history m ∧ Calculated right rom a history n := by
  obtain ⟨xs,log,powers,front,body,zero,totals,setup,callLog,domain,shifts,reset,rows,args,resultLog,weights,layout,final,m,n,
      ⟨left⟩,⟨otherRun⟩⟩ := d.finish e ok same
  exact ⟨_,_,_,.mk left,.mk otherRun⟩

#print axioms Calculated.bound
#print axioms Calculated.inputs
#print axioms Calculated.outside
#print axioms ScalePlan.calculated
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
