import Proofs.KzgVerifyCellKzgProofBatch.Challenge

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals KzgError Bytes48
  bytesToKzgCommitment bytesToKzgProof cellToCosetEvals verifyCellKzgProofBatch
  verifyCellKzgProofBatchImpl)
open Crypto.Reference.KzgCellIndices
open BatchResult

def readCommitment : Bytes48 × Nat → Except KzgError KZGCommitment
  | (b,i) => match bytesToKzgCommitment b with
    | .ok c => .ok c
    | .error _ => .error (.invalidCommitment (some i))

def readProof : Bytes48 × Nat → Except KzgError KZGProof
  | (b,i) => match bytesToKzgProof b with
    | .ok p => .ok p
    | .error _ => .error (.invalidProof (some i))

def afterIndices (v : Input) : Except KzgError Bool := do
  let cs ← v.commitments.zipIdx.mapM readCommitment
  let (kept, places) := scan cs.toList
  let es ← v.cells.mapM cellToCosetEvals
  let ps ← v.proofs.zipIdx.mapM readProof
  verifyCellKzgProofBatchImpl v.setup kept places (v.indices.map indexValue).toArray es ps

theorem checked (v : Input) (hc : v.cells.size = v.commitments.size)
    (hp : v.proofs.size = v.commitments.size) (hi : v.indices.length = v.commitments.size)
    (valid : check v.indices = .ok) :
    reference v = run v.capacity (required v.commitments.size) (fun _ => afterIndices v) := by
  rw [check_upstream] at valid
  have accepted : upstreamRejects v.indices = false := by
    cases h : upstreamRejects v.indices <;> simp_all
  unfold upstreamRejects at accepted
  unfold reference
  congr 1
  funext _
  rw [verifyCellKzgProofBatch, if_neg (not_not.mpr hc), if_neg (not_not.mpr hp),
    if_neg (by simp [hi]), if_neg (by rw [accepted]; decide)]
  simp only [afterIndices, scan_upstream]
  rfl

theorem reference_core (v : Input) (space : required v.commitments.size ≤ v.capacity)
    (hc : v.cells.size = v.commitments.size) (hp : v.proofs.size = v.commitments.size)
    (hi : v.indices.length = v.commitments.size) (valid : check v.indices = .ok)
    (cs : Array KZGCommitment) (es : Array CosetEvals) (ps : Array KZGProof)
    (commitments : v.commitments.zipIdx.mapM readCommitment = .ok cs)
    (cells : v.cells.mapM cellToCosetEvals = .ok es)
    (proofs : v.proofs.zipIdx.mapM readProof = .ok ps) (result : Bool) :
    reference v = (0, some result) ↔
      verifyCellKzgProofBatchImpl v.setup (scan cs.toList).1 (scan cs.toList).2
        (v.indices.map indexValue).toArray es ps = .ok result := by
  rw [checked v hc hp hi valid, BatchResult.success, and_iff_right space]
  simp only [afterIndices, commitments, cells, proofs, Bind.bind, Except.bind]

#print axioms checked
#print axioms reference_core
end Crypto.Kzg.VerifyCellKzgProofBatch
