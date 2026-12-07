import Proofs.P256PointDouble.RISCVBorrowed

namespace Crypto.P256.PointDouble.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op observations callerEnter callerLeave)
open Crypto.P256.PointLoad.RISCV64 (fieldCode)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem observations_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [observations, List.length_cons, ih]

private theorem call_count (i : CallIndex) (s : CPU) :
    (callTrace i s).length = (arguments (operation i) ++ [jump i]).length + (fieldCode (operation i).kind).length := by
  simp only [callTrace, List.length_append, observations_count, Crypto.AES128CTR.RISCV64.observations_length]

private def arithmeticSteps (indices : List CallIndex) : Nat :=
  (indices.map fun i => (arguments (operation i) ++ [jump i]).length + (fieldCode (operation i).kind).length).sum

private theorem arithmetic_count (indices : List CallIndex) (s : CPU) :
    (arithmeticTrace indices s).length = arithmeticSteps indices := by
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [arithmeticTrace, List.length_append, call_count, ih, arithmeticSteps,
      List.map_cons, List.sum_cons]

def instructionBound : Nat := 16000
def stackBound : Nat := 464

theorem invocation_bound (s t : CPU) : (invocationTrace s t).length ≤ instructionBound := by
  simp only [invocationTrace, List.length_append, observations_count, arithmetic_count]
  decide +kernel

end Crypto.P256.PointDouble.RISCV64
