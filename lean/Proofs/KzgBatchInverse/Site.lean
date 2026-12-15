import Proofs.KzgBatchInverse.Request

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address)

inductive Site
  | forward | invert | output | suffix
  deriving DecidableEq

def Site.first (c : Site) (sp dest : Address) : Address :=
  match c with
  | .output => dest
  | .suffix => sp + 32#64
  | _ => sp

def Site.second (c : Site) (sp src : Address) : Address :=
  match c with
  | .invert | .output => sp + 32#64
  | _ => src

def Site.third (c : Site) (sp old : Address) : Address :=
  match c with
  | .invert => old
  | .forward => sp + 32#64
  | _ => sp

end Crypto.Kzg.BatchInverse
