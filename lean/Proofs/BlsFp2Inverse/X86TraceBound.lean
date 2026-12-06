import Proofs.BlsFp2Inverse.X86ScalarCalls
import Proofs.BlsFp2Inverse.X86WrapperPublic

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

theorem add_trace_length {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {trace : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.x86Instructions base authority s ops trace t) :
    trace.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem neg_trace_length {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {trace : List Event}
    (path : Crypto.BlsFpNeg.X86_64.Replay Crypto.BlsFpNeg.x86Instructions base authority s ops trace t) :
    trace.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem mul_trace_length (ops : List Instr) (s : Cpu) :
    (Crypto.BlsFpMul.X86_64.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => exact congrArg Nat.succ (ih (step i s))

theorem prefix_length {base : Val} {authority : Authority} {site : Site} {s : Cpu} {trace : List Event}
    (path : Crypto.Poly1305.X86_64.Replay x86Instructions base authority s (arguments site) trace (actualArgs site s)) :
    (prefixTrace site s trace).length ≤ 4 := by
  have count : (arguments site).length ≤ 3 := by cases site <;> decide
  rw [prefixTrace, List.length_append, fragment_observed path (args_scalar site),
    Crypto.AES128CTR.X86_64.observations_length]
  simpa using Nat.add_le_add_right count 1

def leafBound : Operation → Nat
  | .multiply => Crypto.BlsFpMul.X86_64.code.length
  | .add => Crypto.BlsFpAdd.X86_64.code.length
  | .inverse => Crypto.BlsFpInverse.X86_64.instructionBound
  | .negate => Crypto.BlsFpNeg.X86_64.program.length

def siteBound (site : Site) : Nat := 4 + leafBound site.operation

theorem stage_trace_bound {base : Val} {authority : Authority} {site : Site} {s : Cpu} {setup child : List Event}
    (path : Crypto.Poly1305.X86_64.Replay x86Instructions base authority s (arguments site) setup (actualArgs site s))
    (limit : child.length ≤ leafBound site.operation) :
    (prefixTrace site s setup ++ child).length ≤ siteBound site := by
  rw [List.length_append]
  exact Nat.add_le_add (prefix_length path) limit

end Crypto.BlsFp2Inverse.X86_64
