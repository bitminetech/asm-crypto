import Proofs.BlsFp2Inverse.X86ScalarCalls
import Proofs.BlsFp2Inverse.X86MulStage
import Proofs.BlsFp2Inverse.X86WrapperPublic

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event)

theorem add_trace_length {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {trace : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay (codeBytes fast .add) base authority s ops trace t) :
    trace.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem neg_trace_length {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {trace : List Event}
    (path : Crypto.BlsFpNeg.X86_64.Replay (codeBytes fast .negate) base authority s ops trace t) :
    trace.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem mul_trace_length (fast : Bool) (s : Cpu) :
    (mulObserve fast s).length = (mulCode fast).length := by
  have baseline (ops : List Instr) (state : Cpu) :
      (Crypto.BlsFpMul.X86_64.StandardCall.observe ops state).length = ops.length := by
    induction ops generalizing state with
    | nil => rfl
    | cons i tail ih => exact congrArg Nat.succ (ih (step i state))
  have adx (ops : List Instr) (state : Cpu) :
      (Crypto.BlsFpMul.X86_64.ADX.observe ops state).length = ops.length := by
    induction ops generalizing state with
    | nil => rfl
    | cons i tail ih => exact congrArg Nat.succ (ih (step i state))
  cases fast
  · exact baseline _ _
  · exact adx _ _

theorem prefix_length {base : Val} {authority : Authority} {site : Site} {s : Cpu} {trace : List Event}
    (path : Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base authority s (arguments site) trace (actualArgs site s)) :
    (prefixTrace fast site s trace).length ≤ 4 := by
  have count : (arguments site).length ≤ 3 := by cases site <;> decide
  rw [prefixTrace, List.length_append, fragment_observed path (args_scalar site),
    Crypto.AES128CTR.X86_64.observations_length]
  simpa using Nat.add_le_add_right count 1

def leafBound (fast : Bool) : Operation → Nat
  | .multiply => (mulCode fast).length
  | .add => Crypto.BlsFpAdd.X86_64.Standard.fullCode.length
  | .inverse => Crypto.BlsFpInverse.X86_64.Standard.instructionBound
  | .negate => Crypto.BlsFpNeg.X86_64.Standard.fullCode.length

def siteBound (fast : Bool) (site : Site) : Nat := 4 + leafBound fast site.operation

theorem stage_trace_bound {base : Val} {authority : Authority} {site : Site} {s : Cpu} {setup child : List Event}
    (path : Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base authority s (arguments site) setup (actualArgs site s))
    (limit : child.length ≤ leafBound fast site.operation) :
    (prefixTrace fast site s setup ++ child).length ≤ siteBound fast site := by
  rw [List.length_append]
  exact Nat.add_le_add (prefix_length path) limit

end Crypto.BlsFp2Inverse.X86_64
