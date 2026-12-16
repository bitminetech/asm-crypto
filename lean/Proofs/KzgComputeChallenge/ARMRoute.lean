import Proofs.KzgComputeChallenge.ARMValidateTest
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

abbrev Record := Trace

def record (es : Trace) : Record := es

def validateBound : Nat := Crypto.KzgValidateG1.ARM64.instructionBound

inductive Route {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) : Record → State → Prop where
  | prefix {es u} (past : History c env fpcr es u) : Route c env fpcr (record es) u
  | wrap {es f u out} (prev : Route c env fpcr es u)
      (edge : Step env es.length u f out)
      (framed : FramedPhase env fpcr es.length u f out)
      : Route c env fpcr (es ++ record f) out
  | validate {es f u out} (prev : Route c env fpcr es u)
      {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
      (run : ValidateRun load h args env es.length f out)
      (framed : FramedSchedule (Crypto.KzgValidateG1.ARM64.imageAt (validateBase base)) (validationEnv load h args env es.length)
        modelStep (modelEnvironment (validationEnv load h args env es.length)) 0 ⟨u,fpcr⟩ f ⟨out,fpcr⟩)
      : Route c env fpcr (es ++ f) out

structure Progress {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (es : Record) (u : State) : Prop where
  path : Route c env fpcr es u
  allowed : Allowed rom base s size es
  bound : es.length ≤ k

variable {base : Word} {s u out : State} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Record}

theorem record_length (xs : Trace) : (record xs).length = xs.length := by
  rfl

theorem Checked.prefix {xs : Trace} (p : Checked c env fpcr k xs u) :
    Progress c env fpcr k (record xs) u := by
  exact ⟨.prefix p.path,p.allowed,p.bound⟩

theorem Progress.add {j : Nat} (p : Progress c env fpcr k es u)
    (path : Route c env fpcr (es ++ f) out) (access : Allowed rom base s size f)
    (limit : f.length ≤ j)  :
    Progress c env fpcr (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Progress.step {xs : Trace} {j : Nat} (p : Progress c env fpcr k es u)
    (edge : Step env es.length u xs out) (limit : xs.length ≤ j) :
    Progress c env fpcr (k + j) (es ++ record xs) out := by
  exact p.add (.wrap p.path edge (lift_schedule edge.path _)) edge.access limit

theorem Progress.validate (p : Progress c env fpcr k es u)
    {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
    (run : ValidateRun load h args env es.length f out) :
    Progress c env fpcr (k + validateBound) (es ++ f) out :=
  p.add (.validate p.path run (lift_schedule run.path _)) run.allowed run.bound

#print axioms Progress.validate
end Crypto.Kzg.ComputeChallenge.ARM64
