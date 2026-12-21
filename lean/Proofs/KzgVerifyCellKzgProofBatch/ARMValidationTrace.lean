import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationStages

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

inductive Trace where
  | screen (xs : List InstructionObservation)
  | keys (xs : List InstructionObservation) (j : Commitments.Journal)
  | cells (xs : List InstructionObservation) (j : Commitments.Journal) (reset : List InstructionObservation) (cs : Cells.Log)
  | proofs (xs : List InstructionObservation) (j : Commitments.Journal) (reset : List InstructionObservation) (cs : Cells.Log)
      (start : List InstructionObservation) (pr : Proofs.Log)

def Trace.length : Trace → Nat
  | .screen xs => xs.length
  | .keys xs j => xs.length + j.length
  | .cells xs j r cs => xs.length + j.length + r.length + cs.length
  | .proofs xs j r cs h pr => xs.length + j.length + r.length + cs.length + h.length + pr.length

def budget (c : Context) (v : Input) :=
  5 * v.indices.length + 110 + v.commitments.size * Commitments.allowance c v.commitments.size +
    v.commitments.size * Cells.allowance + v.commitments.size * Proofs.allowance c

inductive Route where
  | returned
  | commitmentError
  | cellError
  | proofs (p : Prefix) (ys : List CosetEvals) (ps : Option (List KZGProof))

inductive Run (c : Context) (l : Layout) (v : Input) (t : State) : Trace → Route → State → Prop where
  | early {xs u} (path : ScreenPath c v t xs u) (result : NoOutput t u v) :
      Run c l v t (.screen xs) .returned u
  | keys {xs j s u} (start : Start c l v t xs s) (ran : Commitments.Loop c l v t s j none u) :
      Run c l v t (.keys xs j) .commitmentError u
  | cells {xs j p s reset cs u} (keys : Keys c l v t xs j p s)
      (init : Path c s reset (Cells.beginCells s)) (ran : Cells.Run c l v t p (Cells.beginCells s) cs none u) :
      Run c l v t (.cells xs j reset cs) .cellError u
  | proofs {xs j p reset cs ys s start pr ps u} (cells : ParsedCells c l v t xs j p reset cs ys s)
      (init : Path c s start (Proofs.beginProofs s))
      (ran : Proofs.Run c l v t p ys (Proofs.beginProofs s) pr ps u) :
      Run c l v t (.proofs xs j reset cs start pr) (.proofs p ys ps) u

variable {trace : Trace}

theorem Run.earlyResult (h : Run c l v t trace .returned s) : NoOutput t s v := by
  cases h with
  | early _ result => exact result

theorem Run.commitment (h : Run c l v t trace .commitmentError s) : Commitments.Invalid c v t s := by
  cases h with
  | keys _ ran => exact ran.failure

theorem Run.cell (h : Run c l v t trace .cellError s) : Cells.Invalid c v t s := by
  cases h with
  | cells _ _ ran => exact Cells.failure ran

theorem Run.proof (h : Run c l v t trace (.proofs p ys none) s) : Proofs.Invalid c v t s := by
  cases h with
  | proofs _ _ ran => exact Proofs.failure ran

theorem Run.success (h : Run c l v t trace (.proofs p ys (some ps)) s) :
    Proofs.Completed c l v t p ys ps s := by
  cases h with
  | proofs _ _ ran => exact (Proofs.success ran).1

#print axioms Run.earlyResult
#print axioms Run.commitment
#print axioms Run.cell
#print axioms Run.proof
#print axioms Run.success
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
