import Proofs.KzgComputeChallenge.ARMEncodePair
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

def encodeBound : Nat := 268

open Crypto.Kzg.Challenge.ARM64 (address)

noncomputable def hashBound (image : HashImage) (base : Word) (s : State) (size : Nat) : Nat :=
  Crypto.Kzg.Challenge.ARM64.stepBound + Crypto.Kzg.Challenge.ARM64.Accelerated.budget (address image (hashBase base) .hash)
    (localStack s - 96#64) ((buffers s size).transcript.base + 8#64) (hashBase base + 180#64)

inductive Journey (image : HashImage) {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) : Record → State → Prop where
  | prefix {es u} (past : Route c env fpcr es u) : Journey image c env fpcr es u
  | wrap {es f u out} (prev : Journey image c env fpcr es u)
      (edge : Step env es.length u f out)
      (framed : FramedPhase env fpcr es.length u f out)
      : Journey image c env fpcr (es ++ record f) out
  | hash {es f u out} (prev : Journey image c env fpcr es u)
      {load : HashLoad image c} {a : Hashing c u}
      (run : HashRun load a env fpcr es.length f out)
      : Journey image c env fpcr (es ++ record f) out
  | encode {es f u out} (prev : Journey image c env fpcr es u)
      {load : EncodeLoad c} {a : Encoding c u}
      (run : EncodeRun load a env fpcr es.length f out)
      : Journey image c env fpcr (es ++ record f) out

structure Advanced (image : HashImage) {base : Word} {s : State} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (fpcr : BitVec 32) (k : Nat)
    (es : Record) (u : State) : Prop where
  path : Journey image c env fpcr es u
  allowed : Allowed rom base s size es
  bound : es.length ≤ k

variable {image : HashImage} {base : Word} {s u out : State} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Record}

theorem Progress.start (image : HashImage) (p : Progress c env fpcr k es u) :
    Advanced image c env fpcr k es u :=
  ⟨.prefix p.path,p.allowed,p.bound⟩

theorem Advanced.add {j : Nat} (p : Advanced image c env fpcr k es u)
    (path : Journey image c env fpcr (es ++ f) out) (access : Allowed rom base s size f)
    (limit : f.length ≤ j)  :
    Advanced image c env fpcr (k + j) (es ++ f) out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Advanced.step {xs : Trace} {j : Nat} (p : Advanced image c env fpcr k es u)
    (edge : Step env es.length u xs out) (limit : xs.length ≤ j) :
    Advanced image c env fpcr (k + j) (es ++ record xs) out := by
  exact p.add (.wrap p.path edge (lift_schedule edge.path _)) edge.access limit

theorem Advanced.hash {xs : Trace} (p : Advanced image c env fpcr k es u)
    {load : HashLoad image c} {a : Hashing c u}
    (run : HashRun load a env fpcr es.length xs out) :
    Advanced image c env fpcr (k + hashBound image base s size) (es ++ record xs) out := by
  have limit := run.bound
  rw [Crypto.Kzg.Challenge.ARM64.fullBound,Crypto.Kzg.Challenge.ARM64.scratchData,a.args.stack,a.args.work] at limit
  exact p.add (.hash p.path run) run.allowed limit

theorem Advanced.encode {xs : Trace} (p : Advanced image c env fpcr k es u)
    {load : EncodeLoad c} {a : Encoding c u}
    (run : EncodeRun load a env fpcr es.length xs out) :
    Advanced image c env fpcr (k + encodeBound) (es ++ record xs) out := by
  exact p.add (.encode p.path run) run.access run.bound

#print axioms Advanced.hash
#print axioms Advanced.encode
end Crypto.Kzg.ComputeChallenge.ARM64
