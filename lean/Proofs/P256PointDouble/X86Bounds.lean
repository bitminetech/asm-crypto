import Proofs.P256PointDouble.X86PublicBorrow

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (fieldCode)
open Crypto.X86_64.LocalReplay (observe)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

private theorem field_count (ops : List Instr) (s : Cpu) : (observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]

private theorem call_count (i : CallIndex) (s : Cpu) :
    (callTrace i s).length = (arguments (operation i)).length + 1 + (fieldCode (operation i).kind).length := by
  simp only [callTrace, List.length_append, List.length_cons, List.length_nil, parent_trace_length, field_count]

private def arithmeticSteps (indices : List CallIndex) : Nat :=
  (indices.map fun i => (arguments (operation i)).length + 1 + (fieldCode (operation i).kind).length).sum

private theorem arithmetic_count (indices : List CallIndex) (s : Cpu) :
    (arithmeticTrace indices s).length = arithmeticSteps indices := by
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [arithmeticTrace, List.length_append, call_count, ih, arithmeticSteps,
      List.map_cons, List.sum_cons]

def instructionBound : Nat := 16000
def stackBound : Nat := 432

theorem invocation_bound (s t : Cpu) : (invocationTrace s t).length ≤ instructionBound := by
  simp only [invocationTrace, List.length_append, parent_trace_length, arithmetic_count]
  decide +kernel

end Crypto.P256.PointDouble.X86_64
