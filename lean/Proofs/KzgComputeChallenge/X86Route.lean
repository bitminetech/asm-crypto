import Proofs.KzgComputeChallenge.X86ValidateTest
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

abbrev Record := Trace

def record (es : Trace) : Record := es

def validateBound (profile : Profile) : Nat := Crypto.KzgValidateG1.X86_64.instructionBound profile.adx

inductive Route {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) : Record → Cpu → Prop where
  | prefix {es u} (past : History c env es u) : Route c env (record es) u
  | wrap {es f u out} (prev : Route c env es u)
      (edge : Step (c := c) env es.length u f out)
      : Route c env (es ++ record f) out
  | validate {es f u out} (prev : Route c env es u)
      {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
      (run : ValidateRun load h args env es.length f out)
      : Route c env (es ++ f) out

structure Progress {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) (k : Nat)
    (es : Record) (u : Cpu) : Prop where
  path : Route c env es u
  allowed : Allowed rom profile base s size es
  bound : es.length ≤ k

variable {profile : Profile} {base : Val} {s u out : Cpu} {size k : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}

theorem record_length (xs : Trace) : (record xs).length = xs.length := by
  rfl

theorem Checked.prefix {xs : Trace} (p : Checked c env k xs u) :
    Progress c env k (record xs) u := by
  exact ⟨.prefix p.path,p.allowed,p.bound⟩

theorem Progress.add {j : Nat} (p : Progress c env k es u)
    (path : Route c env (es ++ f) out) (access : Allowed rom profile base s size f)
    (limit : f.length ≤ j)  :
    Progress c env (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Progress.step {xs : Trace} {j : Nat} (p : Progress c env k es u)
    (edge : Step (c := c) env es.length u xs out) (limit : xs.length ≤ j) :
    Progress c env (k + j) (es ++ record xs) out := by
  exact p.add (.wrap p.path edge) edge.access limit

theorem Progress.validate (p : Progress c env k es u)
    {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
    (run : ValidateRun load h args env es.length f out) :
    Progress c env (k + validateBound profile) (es ++ f) out :=
  p.add (.validate p.path run) run.allowed run.bound

#print axioms Progress.validate
end Crypto.Kzg.ComputeChallenge.X86_64
