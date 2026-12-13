import EthLib.Base.ByteOrder
import EthLib.Cryptography.Exports.Kzg

namespace Crypto.Reference.KzgCellIndices

/-- One cell index in the assembly API is an unsigned 64-bit little-endian word. -/
abbrev IndexBytes := Vector UInt8 8

def indexValue (bytes : IndexBytes) : Nat :=
  EthLib.Base.ByteOrder.ofLE bytes

def cellsPerExtendedBlob : Nat := 128

/-- The return values used by the core KZG interface. -/
inductive Status where
  | ok
  | cellIndex
  deriving DecidableEq, Repr

def Status.number : Status → Nat
  | .ok => 0
  | .cellIndex => 16

/-- The number of leading valid indices. The first index at or above 128
    ends the scan, even when more indices follow it. -/
def validPrefix : List IndexBytes → Nat
  | [] => 0
  | index :: rest =>
    if indexValue index < cellsPerExtendedBlob then 1 + validPrefix rest else 0

/-- Every supplied index must be a cell in the extended blob. -/
def check (indices : List IndexBytes) : Status :=
  if indices.all (fun index => decide (indexValue index < cellsPerExtendedBlob))
  then .ok else .cellIndex

/-- A failed invocation reads through the first invalid index. -/
def reads (indices : List IndexBytes) : Nat :=
  match check indices with
  | .ok => indices.length
  | .cellIndex => validPrefix indices + 1

theorem check_nil : check [] = .ok := rfl

theorem check_cons_valid {index : IndexBytes} (rest : List IndexBytes)
    (valid : indexValue index < cellsPerExtendedBlob) :
    check (index :: rest) = check rest := by
  simp [check, valid]

theorem check_cons_invalid {index : IndexBytes} (rest : List IndexBytes)
    (invalid : cellsPerExtendedBlob ≤ indexValue index) :
    check (index :: rest) = .cellIndex := by
  simp [check, Nat.not_lt_of_ge invalid]

theorem validPrefix_le (indices : List IndexBytes) : validPrefix indices ≤ indices.length := by
  induction indices with
  | nil => simp [validPrefix]
  | cons index rest ih =>
      simp only [validPrefix, List.length_cons]
      split <;> omega

theorem prefix_eq_length_iff (indices : List IndexBytes) :
    validPrefix indices = indices.length ↔ check indices = .ok := by
  induction indices with
  | nil => simp [validPrefix, check]
  | cons index rest ih =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · rw [check_cons_valid rest valid, ← ih]
        simp only [validPrefix, if_pos valid, List.length_cons]
        omega
      · rw [check_cons_invalid rest (Nat.le_of_not_gt valid)]
        simp [validPrefix, valid]

theorem reads_le (indices : List IndexBytes) : reads indices ≤ indices.length := by
  unfold reads
  split
  · omega
  · have bound := validPrefix_le indices
    have different := mt (prefix_eq_length_iff indices).mp (by simp_all)
    omega


open EthLib.Cryptography.Kzg in
/-- The assembly index words denote the same natural numbers as the upstream cell-index guard. -/
def upstreamRejects (indices : List IndexBytes) : Bool :=
  (indices.map indexValue).toArray.any (· ≥ Constants.CELLS_PER_EXT_BLOB)

theorem check_upstream (indices : List IndexBytes) :
    check indices = if upstreamRejects indices then .cellIndex else .ok := by
  unfold upstreamRejects
  rw [List.any_toArray]
  induction indices with
  | nil => rfl
  | cons i is ih =>
    by_cases valid : indexValue i < cellsPerExtendedBlob
    · rw [check_cons_valid is valid, ih]
      simp [List.any_cons, Nat.not_le.mpr (show indexValue i < EthLib.Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB from valid)]
    · have bad := Nat.le_of_not_gt valid
      rw [check_cons_invalid is bad]
      simp [List.any_cons, show EthLib.Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB ≤ indexValue i from bad]

def upstreamStatus (indices : List IndexBytes) : Nat :=
  if upstreamRejects indices then 16 else 0

theorem check_number_upstream (indices : List IndexBytes) :
    (check indices).number = upstreamStatus indices := by
  rw [check_upstream, upstreamStatus]
  cases upstreamRejects indices <;> rfl

open EthLib.Cryptography.Kzg in
/-- Upon passing the three length checks, a rejected vector gives the upstream index error. -/
theorem upstream_batch_rejects (setup : TrustedSetup) (commitments : Array Bytes48)
    (indices : List IndexBytes) (cells : Array Cell) (proofs : Array Bytes48)
    (cellsLength : cells.size = commitments.size) (proofsLength : proofs.size = commitments.size)
    (indicesLength : (indices.map indexValue).toArray.size = commitments.size)
    (rejected : check indices = .cellIndex) :
    verifyCellKzgProofBatch setup commitments (indices.map indexValue).toArray cells proofs =
      .error (.cellIndexOutOfBounds (((indices.map indexValue).toArray.find?
        (· ≥ Constants.CELLS_PER_EXT_BLOB)).getD 0)) := by
  have any : upstreamRejects indices = true := by
    rw [check_upstream] at rejected
    split at rejected <;> simp_all
  simp [verifyCellKzgProofBatch, cellsLength, proofsLength, indicesLength, upstreamRejects] at any ⊢
  rw [if_pos any]
  rfl


open EthLib.Cryptography.Kzg in
theorem upstream_recovery_rejects (setup : TrustedSetup) (indices : List IndexBytes) (cells : Array Cell)
    (size : cells.size = (indices.map indexValue).toArray.size)
    (minimum : Constants.CELLS_PER_EXT_BLOB / 2 ≤ (indices.map indexValue).toArray.size)
    (maximum : (indices.map indexValue).toArray.size ≤ Constants.CELLS_PER_EXT_BLOB)
    (rejected : check indices = .cellIndex) :
    recoverCellsAndKzgProofs setup (indices.map indexValue).toArray cells =
      .error (.cellIndexOutOfBounds (((indices.map indexValue).toArray.find?
        (· ≥ Constants.CELLS_PER_EXT_BLOB)).getD 0)) := by
  have any : upstreamRejects indices = true := by
    rw [check_upstream] at rejected
    split at rejected <;> simp_all
  unfold upstreamRejects at any
  rw [recoverCellsAndKzgProofs]
  simp only [size, ne_eq, not_true_eq_false, if_false, Nat.not_lt.mpr minimum,
    Nat.not_lt.mpr maximum, any, if_true]
  rfl


open EthLib.Cryptography.Kzg EthLib.Cryptography.Kzg.Exports in
theorem upstream_challenge_rejects
    (commitments : Array ByteArray) (commitmentIndicesBE cellIndicesBE : ByteArray)
    (cosetsEvals proofs : Array ByteArray) (commitmentIndices : Array Nat)
    (decodedCommitments : Array Bytes48) (validatedCommitments : Array KZGCommitment)
    (indices : List IndexBytes)
    (commitmentIndexParse : unpackIndicesBE commitmentIndicesBE = .ok commitmentIndices)
    (cellIndexParse : unpackIndicesBE cellIndicesBE = .ok (indices.map indexValue).toArray)
    (cellIndexCount : (indices.map indexValue).toArray.size = commitmentIndices.size)
    (evalCount : cosetsEvals.size = commitmentIndices.size)
    (proofCount : proofs.size = commitmentIndices.size)
    (commitmentParse : commitments.mapM parseCommitment = .ok decodedCommitments)
    (commitmentValidation : decodedCommitments.zipIdx.mapM (fun entry =>
      match bytesToKzgCommitment entry.1 with
      | .ok c => Except.ok c
      | .error _ => throw (KzgError.invalidCommitment (some entry.2))) = Except.ok validatedCommitments)
    (commitmentBounds : commitmentIndices.any (· ≥ validatedCommitments.size) = false)
    (rejected : check indices = .cellIndex) :
    computeVerifyCellKzgProofBatchChallengeExport commitments commitmentIndicesBE cellIndicesBE cosetsEvals proofs =
      EthLib.Exports.toResult none (.error (KzgError.cellIndexOutOfBounds
        (((indices.map indexValue).toArray.find? (· ≥ Constants.CELLS_PER_EXT_BLOB)).getD 0))) := by
  have any : upstreamRejects indices = true := by
    rw [check_upstream] at rejected
    split at rejected <;> simp_all
  unfold upstreamRejects at any
  have evalCountEq := evalCount.trans cellIndexCount.symm
  have proofCountEq := proofCount.trans cellIndexCount.symm
  simp only [computeVerifyCellKzgProofBatchChallengeExport, commitmentIndexParse, cellIndexParse,
    bind, pure, Except.bind, Except.pure, ← cellIndexCount, evalCountEq, proofCountEq, ne_eq, not_true_eq_false,
    if_false, commitmentParse, any, if_true]
  erw [commitmentValidation]
  have bounds := commitmentBounds
  rw [← cellIndexCount] at bounds
  simp only [bounds, Bool.false_eq_true, if_false]

end Crypto.Reference.KzgCellIndices
