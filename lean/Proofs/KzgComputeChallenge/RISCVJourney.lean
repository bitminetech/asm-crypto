import Proofs.KzgComputeChallenge.RISCVEncodePair
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64.SailPort

def encodeBound : Nat := Crypto.Kzg.FrToBytes.RISCV64.stepBound

def hashBound : Nat := Crypto.Kzg.Challenge.RISCV64.stepBound

inductive Journey (image : HashImage) {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) : Record → Machine → CPU → Prop where
  | prefix {es m u} (past : Route c env es m u) : Journey image c env es m u
  | wrap {es f m n u out} (prev : Journey image c env es m u)
      (edge : Step env es.length m u f n out)
      : Journey image c env (es ++ record f) n out
  | hash {es f m n u out} (prev : Journey image c env es m u)
      {load : HashLoad image c} {a : Hashing c u}
      (run : HashRun (m := m) load a env es.length f n out)
      : Journey image c env (es ++ record f) n out
  | encode {es f m n u out} (prev : Journey image c env es m u)
      {load : EncodeLoad c} {a : Encoding c u}
      (run : EncodeRun (m := m) load a env es.length f n out)
      : Journey image c env (es ++ record f) n out

structure Advanced (image : HashImage) {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (k : Nat)
    (es : Record) (m : Machine) (u : CPU) : Prop where
  path : Journey image c env es m u
  allowed : ∀ e ∈ es, e.owned (scope rom base s size)
  bound : es.length ≤ k
  state : StateAgrees m u
  system : SystemRegistersAgree env.machine m

variable {image : HashImage} {base : Addr} {s u out : CPU} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}

theorem Progress.start (image : HashImage) (p : Progress c env k es m u) :
    Advanced image c env k es m u :=
  ⟨.prefix p.path,p.allowed,p.bound,p.state,p.system⟩

theorem Advanced.add {j : Nat} (p : Advanced image c env k es m u)
    (path : Journey image c env (es ++ f) n out) (access : ∀ e ∈ f, e.owned (scope rom base s size))
    (limit : f.length ≤ j) (alive : StateAgrees n out) (system : SystemRegistersAgree m n) :
    Advanced image c env (k + j) (es ++ f) n out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit,alive,p.system.trans system⟩

theorem Advanced.step {xs : Trace} {j : Nat} (p : Advanced image c env k es m u)
    (edge : Step env es.length m u xs n out) (limit : xs.length ≤ j) :
    Advanced image c env (k + j) (es ++ record xs) n out := by
  refine p.add (.wrap p.path edge) ?_ (by rw [record_length];exact limit) edge.state edge.system
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact edge.access zs mem b hb

theorem Advanced.hash {xs : Trace} (p : Advanced image c env k es m u)
    {load : HashLoad image c} {a : Hashing c u}
    (run : HashRun (m := m) load a env es.length xs n out) :
    Advanced image c env (k + hashBound) (es ++ record xs) n out := by
  refine p.add (.hash p.path run) ?_ (by rw [record_length];exact run.bound) run.agrees.1 run.agrees.2
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact run.allowed zs mem b hb

theorem Advanced.encode {xs : Trace} (p : Advanced image c env k es m u)
    {load : EncodeLoad c} {a : Encoding c u}
    (run : EncodeRun (m := m) load a env es.length xs n out) :
    Advanced image c env (k + encodeBound) (es ++ record xs) n out := by
  refine p.add (.encode p.path run) ?_ (by rw [record_length];exact run.bound) run.state run.system
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact run.access zs mem b hb

#print axioms Advanced.hash
#print axioms Advanced.encode
end Crypto.Kzg.ComputeChallenge.RISCV64
