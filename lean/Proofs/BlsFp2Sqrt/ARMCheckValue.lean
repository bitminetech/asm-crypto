import Proofs.BlsFp2Sqrt.ARMCheckTrace
import Proofs.BlsFp2Sqrt.WordSelection
import Proofs.BlsG1Add.ARMSelectorPredicates

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSqrt (differences differences_zero)
open Crypto.BlsG1Add.ARM64 (boolWord zero_register)
open Crypto.Poly1305.ARM64 (run_append)

theorem read_differences (mem : Memory) (a b : BitVec 64) :
    diffFold mem 6 a b 0#64 = differences (readWords mem a) (readWords mem b) := by
  simp [diffFold, differences, readWords, BitVec.add_assoc]

theorem compare_pair_flag (s : State) (reg : BitVec 5) (dst : reg ≠ 31#5)
    (counter : s.readReg64 .x16 = 6#64) (zero : s.readReg64 .x15 = 0#64)
    (left : readableWords s.mem 6 (s.readReg64 .x13))
    (right : readableWords s.mem 6 (s.readReg64 .x14)) :
    let code := compareLoop 6 ++ [compareZero .x15, setIfEqual (.gpr reg)]
    (runDecoded code s).readReg64 (.gpr reg) =
      boolWord ((readWords s.mem (s.readReg64 .x13)).value ==
        (readWords s.mem (s.readReg64 .x14)).value) := by
  intro code
  change (runDecoded (compareLoop 6 ++ _) s).readReg64 _ = _
  rw [run_append]
  change (runDecoded (Crypto.BlsG1Add.ARM64.isZero .x15 (.gpr reg)) (runDecoded (compareLoop 6) s)).readReg64 _ = _
  rw [zero_register _ _ _ dst]
  have result := check_loop 6 s (by decide) counter left right
  rw [result.difference, zero, read_differences]
  congr 1
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => beq_iff_eq.mpr (differences_zero _ _ |>.mp (beq_iff_eq.mp h)),
    fun h => beq_iff_eq.mpr (differences_zero _ _ |>.mpr (beq_iff_eq.mp h))⟩

end Crypto.BlsFp2Sqrt.ARM64
