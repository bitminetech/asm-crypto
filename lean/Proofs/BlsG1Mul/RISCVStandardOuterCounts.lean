import Proofs.BlsG1Mul.RISCVStandardChildCounts
import Proofs.BlsG1Mul.RISCVStandardCopyPublic
import Proofs.BlsG1Mul.RISCVStandardBitTrace
import Proofs.BlsG1Mul.RISCVStandardCallSetup
import Proofs.BlsG1Mul.RISCVStandardInitCounter
import Proofs.BlsG1Mul.RISCVStandardEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op observations)

theorem observations_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.length_cons, ih]

theorem copy_count (s : CPU) (n : Nat) : (copyTrace s n).length = n * roundCopy.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copyTrace, List.length_append, observations_count, ih, Nat.succ_mul]

theorem select_count (s : CPU) (n : Nat) : (selectTrace s n).length = n * selectRound.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectTrace, List.length_append, observations_count, ih, Nat.succ_mul]

def doubleCount := doubleSetup.length + 1 + Crypto.BlsG1Double.Standard.RISCV64.traceBound
def addCount := addArgs.length + 1 + Crypto.BlsG1Add.Standard.RISCV64.scalarAddCount
def selectionCount := bitArgs.length + 18 * selectRound.length + addCount
def bodyCount := doubleCount + (copyArgs.length + 18 * roundCopy.length) + selectionCount
def roundCount := bodyCount + latch.length
def finalCount := finalArgs.length + 1 + Crypto.BlsG1Add.Standard.RISCV64.scalarAddCount
def initFinalCount := initArgs.length + 18 * roundCopy.length + initCounter.length + (256 * roundCount + finalCount)
def traceCount := (span 0 14).length + enterPointers.length + (initFinalCount + leave.length)
end Crypto.BlsG1Mul.Standard.RISCV64
