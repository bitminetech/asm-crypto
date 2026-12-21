import Proofs.KzgVerifyCellKzgProofBatch.X86PacketVerdict
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Crypto.X86_64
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
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : Cpu}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.X86_64 (instructionBound)

variable {totals setup callLog domain : Events} {z : Cpu}

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {events : Events} {m : Cpu}

theorem Verdict.stackPost (r : Verdict j rom a events m) :
    m.regs.get .rsp = (stack u).body ∧ m.ms = none := by
  cases r with
  | mk _ after =>
    cases after with
    | mk _ args _ _ _ result _ _ =>
      have top := args.fields.2.2.2.1
      refine ⟨result.top.trans ?_,result.live⟩
      rw [top]
      bv_omega

#print axioms Verdict.stackPost
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
