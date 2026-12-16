import Proofs.KzgComputeChallenge.X86EncodePair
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

def encodeBound : Nat := Crypto.Kzg.FrToBytes.X86_64.stepBound

def hashBound : Nat := Crypto.Kzg.Challenge.X86_64.stepBound

inductive Journey (image : HashImage) {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) : Record → Cpu → Prop where
  | prefix {es u} (past : Route c env es u) : Journey image c env es u
  | wrap {es f u out} (prev : Journey image c env es u)
      (edge : Step (c := c) env es.length u f out)
      : Journey image c env (es ++ record f) out
  | hash {es f u out} (prev : Journey image c env es u)
      {load : HashLoad image c} {a : Hashing c u}
      (run : HashRun load a env es.length f out)
      : Journey image c env (es ++ record f) out
  | encode {es f u out} (prev : Journey image c env es u)
      {load : EncodeLoad c} {a : Encoding c u}
      (run : EncodeRun load a env es.length f out)
      : Journey image c env (es ++ record f) out

structure Advanced (image : HashImage) {profile : Profile} {base : Val} {s : Cpu} {size : Nat}
    (c : Invocation rom profile base s size) (env : Environment c) (k : Nat)
    (es : Record) (u : Cpu) : Prop where
  path : Journey image c env es u
  allowed : Allowed rom profile base s size es
  bound : es.length ≤ k

variable {image : HashImage} {profile : Profile} {base : Val} {s u out : Cpu} {size k : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}

theorem Progress.start (image : HashImage) (p : Progress c env k es u) :
    Advanced image c env k es u :=
  ⟨.prefix p.path,p.allowed,p.bound⟩

theorem Advanced.add {j : Nat} (p : Advanced image c env k es u)
    (path : Journey image c env (es ++ f) out) (access : Allowed rom profile base s size f)
    (limit : f.length ≤ j)  :
    Advanced image c env (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Advanced.step {xs : Trace} {j : Nat} (p : Advanced image c env k es u)
    (edge : Step (c := c) env es.length u xs out) (limit : xs.length ≤ j) :
    Advanced image c env (k + j) (es ++ record xs) out := by
  exact p.add (.wrap p.path edge) edge.access limit

theorem Advanced.hash {xs : Trace} (p : Advanced image c env k es u)
    {load : HashLoad image c} {a : Hashing c u}
    (run : HashRun load a env es.length xs out) :
    Advanced image c env (k + hashBound) (es ++ record xs) out := by
  exact p.add (.hash p.path run) run.allowed run.bound

theorem Advanced.encode {xs : Trace} (p : Advanced image c env k es u)
    {load : EncodeLoad c} {a : Encoding c u}
    (run : EncodeRun load a env es.length xs out) :
    Advanced image c env (k + encodeBound) (es ++ record xs) out := by
  exact p.add (.encode p.path run) run.access run.bound

#print axioms Advanced.hash
#print axioms Advanced.encode
end Crypto.Kzg.ComputeChallenge.X86_64
