import Proofs.BlsFinalExponentiation.Plan

namespace Crypto.BlsFinalExponentiation

def Site.arg0 (s : Site) : Argument := .data s.src

def Site.arg1 (s : Site) : Argument :=
  match s.op with
  | .multiply r => .data r
  | .power e => .exponent e
  | _ => .data s.dst

def Site.arg2 (s : Site) : Option Argument :=
  match s.op with
  | .multiply _ | .power _ => some (.data s.dst)
  | _ => none

theorem Site.args (s : Site) : s.arguments = s.arg0 :: s.arg1 :: s.arg2.toList := by
  rcases s with ⟨op,src,dst⟩
  cases op <;> rfl

end Crypto.BlsFinalExponentiation
