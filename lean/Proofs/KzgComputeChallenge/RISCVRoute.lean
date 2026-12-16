import Proofs.KzgComputeChallenge.RISCVValidateTest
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

abbrev Record := List Crypto.KzgValidateG1.RISCV64.Event

def record (es : Trace) : Record := es.map .baseline

def validateBound : Nat := Crypto.KzgValidateG1.RISCV64.instructionBound

inductive Route {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) : Record → Machine → CPU → Prop where
  | prefix {es m u} (past : History c env es m u) : Route c env (record es) m u
  | wrap {es f m n u out} (prev : Route c env es m u)
      (edge : Step env es.length m u f n out)
      : Route c env (es ++ record f) n out
  | validate {es f m n u out} (prev : Route c env es m u)
      {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
      (run : ValidateRun (m := m) load h args env es.length f n out)
      : Route c env (es ++ f) n out

structure Progress {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (k : Nat)
    (es : Record) (m : Machine) (u : CPU) : Prop where
  path : Route c env es m u
  allowed : ∀ e ∈ es, e.owned (scope rom base s size)
  bound : es.length ≤ k
  state : StateAgrees m u
  system : SystemRegistersAgree env.machine m

variable {base : Addr} {s u out : CPU} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}

theorem record_length (xs : Trace) : (record xs).length = xs.length := by
  simp [record]

theorem Checked.prefix {xs : Trace} (p : Checked c env k xs m u) :
    Progress c env k (record xs) m u := by
  refine ⟨.prefix p.path,?_,by rw [record_length];exact p.bound,p.state,p.system⟩
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact p.allowed zs mem b hb

theorem Progress.add {j : Nat} (p : Progress c env k es m u)
    (path : Route c env (es ++ f) n out) (access : ∀ e ∈ f, e.owned (scope rom base s size))
    (limit : f.length ≤ j) (alive : StateAgrees n out) (system : SystemRegistersAgree m n) :
    Progress c env (k + j) (es ++ f) n out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit,alive,p.system.trans system⟩

theorem Progress.step {xs : Trace} {j : Nat} (p : Progress c env k es m u)
    (edge : Step env es.length m u xs n out) (limit : xs.length ≤ j) :
    Progress c env (k + j) (es ++ record xs) n out := by
  refine p.add (.wrap p.path edge) ?_ (by rw [record_length];exact limit) edge.state edge.system
  intro e member a hit
  obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
  exact edge.access zs mem b hb

theorem Progress.validate (p : Progress c env k es m u)
    {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
    (run : ValidateRun (m := m) load h args env es.length f n out) :
    Progress c env (k + validateBound) (es ++ f) n out :=
  p.add (.validate p.path run) run.allowed run.bound run.path.state run.path.system

#print axioms Progress.validate
end Crypto.Kzg.ComputeChallenge.RISCV64
