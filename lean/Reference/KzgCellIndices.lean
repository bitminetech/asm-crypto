import EthLib.Base.ByteOrder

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

end Crypto.Reference.KzgCellIndices
