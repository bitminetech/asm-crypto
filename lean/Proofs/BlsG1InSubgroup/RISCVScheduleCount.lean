import Proofs.BlsG1InSubgroup.RISCVInputPublic
import Proofs.BlsG1InSubgroup.RISCVComparisonEvents

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.BlsG1Double.RISCV64 (testCycle)
open Crypto.BlsG1Mul.Standard.RISCV64 (traceCount)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

private theorem loop_count (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (n : Nat) :
    (loopObservations ops s n).length = n * ops.length := by
  induction n with
  | zero => simp [loopObservations]
  | succ n ih => rw [loopObservations, List.length_append, ih, observations_length, List.length_map, Nat.succ_mul]

private theorem poly_count (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [Crypto.Poly1305.RISCV64.observations, ih]

def inputCount : Nat :=
  (wrapperSpan 0 16).length + (Probe.inputZ.args.length + 6 * testCycle.length) + inputMarker.length

theorem input_count (s : CPU) : (inputEvents s).length = inputCount := by
  simp only [inputEvents,inputProbeEvents,inputCount,List.length_append,observations_length,loop_count,List.length_map]

def fieldCount (i : Fin 10) : Nat :=
  (fieldLaunch i).length + if i.val < 9 then Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length
    else Crypto.BlsFpAdd.RISCV64.Standard.fullCode.length

theorem field_count (s : CPU) (i : Fin 10) : (arithmeticEvents i s).length = fieldCount i := by
  by_cases product : i.val < 9 <;>
    simp only [arithmeticEvents,fieldCount,product,if_true,if_false,List.length_append,observations_length,poly_count]

private theorem block_count (base : Addr) (s : CPU) (sites : List (Fin 10)) :
    (blockEvents base s sites).length = (sites.map fieldCount).sum := by
  induction sites with
  | nil => rfl
  | cons i tail ih =>
    change (_ ++ blockEvents base s tail).length = _
    rw [List.length_append,field_count,ih]
    rfl

def comparisonCount : Nat :=
  (Probe.productZ.args.length + 6 * testCycle.length + productMarker.length) +
  (([0,1,2,3,4] : List (Fin 10)).map fieldCount).sum +
  (compareArgs.length + (6 * compareCycle.length + compareMarker.length)) +
  (([5,6,7,8,9] : List (Fin 10)).map fieldCount).sum +
  ((Probe.sum.args.length + 6 * testCycle.length) + ((wrapperSpan 107 5).length + (wrapperSpan 112 15).length))

theorem comparison_count (base : Addr) (s : CPU) : (comparisonEvents base s).length = comparisonCount := by
  simp only [comparisonCount,comparisonEvents,block_count,List.length_append,productEvents,compareEvents,
    finishEvents,observations_length,loop_count,List.length_map,Nat.add_assoc]

def callCount : Nat :=
  inputCount + ((scalarEntry false).length + traceCount) + ((scalarEntry true).length + traceCount) + comparisonCount

#print axioms input_count
#print axioms comparison_count

end Crypto.BlsG1InSubgroup.RISCV64
