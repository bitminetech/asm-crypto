import Proofs.KzgBatchImages.CellParsing
import Proofs.KzgVerifyCellKzgProofBatch.Pairing
import Proofs.KzgVerifyKzgProof.Point

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open EthLib.Cryptography.Kzg (KzgError Bytes48 KZGCommitment KZGProof CosetEvals
  validateKzgG1Point bytesToKzgCommitment bytesToKzgProof uncompressG1 cellToCosetEvals)
open Crypto.Reference.KzgCellIndices
open BatchResult
open BatchImages.CellParsing
open VerifyKzgProof (validation)

structure Ready (v : Input) : Prop where
  space : required v.commitments.size ≤ v.capacity
  cells : v.cells.size = v.commitments.size
  proofs : v.proofs.size = v.commitments.size
  indices : v.indices.length = v.commitments.size
  valid : check v.indices = .ok

structure Parsed (v : Input) (cs : Array KZGCommitment) (es : Array CosetEvals)
    (ps : Array KZGProof) : Prop extends Ready v where
  commitmentsOK : v.commitments.zipIdx.mapM readCommitment = .ok cs
  cellsOK : v.cells.mapM cellToCosetEvals = .ok es
  proofsOK : v.proofs.zipIdx.mapM readProof = .ok ps

variable {v : Input} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}
  {e : KzgError}

theorem Ready.commitment_error (h : Ready v)
    (err : v.commitments.zipIdx.mapM readCommitment = .error e) : reference v = (13,none) := by
  obtain ⟨⟨b,i⟩,_,bad⟩ := failure err
  rw [checked v h.cells h.proofs h.indices h.valid,run,if_neg (Nat.not_lt.mpr h.space)]
  simp only [afterIndices,err,bind,Except.bind]
  simp only [readCommitment] at bad
  split at bad <;> cases bad
  rfl

theorem Ready.cell_error (h : Ready v)
    (ok : v.commitments.zipIdx.mapM readCommitment = .ok cs)
    (err : v.cells.mapM cellToCosetEvals = .error e) : reference v = (10,none) := by
  rw [checked v h.cells h.proofs h.indices h.valid,run,if_neg (Nat.not_lt.mpr h.space)]
  simp only [afterIndices,ok,err,bind,Except.bind,invalid err]

theorem Ready.proof_error (h : Ready v)
    (ok : v.commitments.zipIdx.mapM readCommitment = .ok cs)
    (cells : v.cells.mapM cellToCosetEvals = .ok es)
    (err : v.proofs.zipIdx.mapM readProof = .error e) : reference v = (14,none) := by
  obtain ⟨⟨b,i⟩,_,bad⟩ := failure err
  rw [checked v h.cells h.proofs h.indices h.valid,run,if_neg (Nat.not_lt.mpr h.space)]
  simp only [afterIndices,ok,cells,err,bind,Except.bind]
  simp only [readProof] at bad
  split at bad <;> cases bad
  rfl

private theorem kept (xs : List KZGCommitment) {c : KZGCommitment}
    (hit : c ∈ (scan xs).1) : c ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [scan] at hit
  | append_singleton xs x ih =>
    rw [scan,List.foldl_append,List.foldl_cons,List.foldl_nil,scanStep] at hit
    split at hit
    · exact List.mem_append_left _ (ih hit)
    · rcases Array.mem_push.mp hit with old | rfl
      · exact List.mem_append_left _ (ih old)
      · simp

theorem Parsed.points (h : Parsed v cs es ps) :
    (∃ cg, (scan cs.toList).1.mapM (fun c => uncompressG1 c.bytes) = .ok cg) ∧
    (∃ pg, ps.mapM (fun p => uncompressG1 p.bytes) = .ok pg) := by
  constructor
  · apply complete
    intro c hit
    obtain ⟨⟨b,i⟩,_,ok⟩ := source h.commitmentsOK (show c ∈ cs by simpa using kept _ hit)
    rw [readCommitment,bytesToKzgCommitment,(validation b).1] at ok
    cases hp : validateKzgG1Point b <;> rw [hp] at ok <;> cases ok
    exact ⟨_,(validation b).2 _ hp⟩
  · apply complete
    intro p hit
    obtain ⟨⟨b,i⟩,_,ok⟩ := source h.proofsOK hit
    rw [readProof,bytesToKzgProof,(validation b).1] at ok
    cases hp : validateKzgG1Point b <;> rw [hp] at ok <;> cases ok
    exact ⟨_,(validation b).2 _ hp⟩

#print axioms Ready.commitment_error
#print axioms Ready.cell_error
#print axioms Ready.proof_error
#print axioms Parsed.points
end Crypto.Kzg.VerifyCellKzgProofBatch
