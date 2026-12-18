import Proofs.BlsMiller.Representation
import Proofs.BlsMiller.Run

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsMiller

open Crypto.BlsFp6Mul (reduced fromFp fromFp2)
open Crypto.BlsG2Double (Pair Coordinates)
open EthLib.Cryptography.Bls (Fp2)

theorem fp2_reduced (a : Fp2) : reduced (fromFp2 a) := ⟨a.c0.lt, a.c1.lt⟩

theorem encode_canonical (m : Slot → Option Fp2) : Canonical (encode m) := by
  intro k x eq
  unfold encode at eq
  cases h : m k with
  | none => simp [h] at eq
  | some a =>
    rw [h, Option.map_some] at eq
    exact (Option.some.inj eq) ▸ fp2_reduced a

def nativeScalars (l : Layout) (m : Arm64.Memory) : Pair :=
  (fromFp (scalars l m).1, fromFp (scalars l m).2)

def nativeSlots (l : Layout) (m : Arm64.Memory) :=
  encode (before (point l m) (affine l m))

def compute (l : Layout) (m : Arm64.Memory) (ops : List Stage) :=
  execute (eval (nativeScalars l m)) ops (nativeSlots l m)

theorem execute_append (p : Pair) (a b : List Stage) (m : Slot → Option Pair) :
    execute (eval p) (a ++ b) m =
      (execute (eval p) a m).bind (execute (eval p) b) := by
  induction a generalizing m with
  | nil => rfl
  | cons s tail ih =>
    cases ha : m s.left <;> cases hb : m s.right <;> simp [execute, ha, hb, ih]

variable {l : Layout} {m n : Arm64.Memory} {ops : List Stage}

theorem native_line (steps : PlanExecution l ops m n) (v : l.Valid) (h : Inputs l m)
    {line : Coordinates} (eq : (compute l m ops).bind readLine = some line) :
    BlsG2Double.pointValue n l.line = line := by
  obtain ⟨final, computed, read⟩ := Option.bind_eq_some_iff.mp eq
  exact (steps.values v h.initial computed).line read

theorem native_point (steps : PlanExecution l ops m n) (v : l.Valid) (h : Inputs l m)
    {last : Slot} {state : Coordinates}
    (eq : (compute l m ops).bind (readState last) = some state) :
    pending l n last = state := by
  obtain ⟨final, computed, read⟩ := Option.bind_eq_some_iff.mp eq
  exact (steps.values v h.initial computed).state read

theorem native_run {σ ι : Type} (machine : Machine σ ι) (v : machine.layout.Valid)
    (single : machine.single) {cpu : σ} {plan : List (Stage × Nat)} {start stop : Nat}
    (code : machine.code.valid plan start stop = true) (atStart : machine.atOffset cpu start)
    (h : Inputs machine.layout (machine.mem cpu)) {result : Slot → Option Pair}
    (eq : compute machine.layout (machine.mem cpu) (plan.map Prod.fst) = some result) :
    ∃ out events, Walk machine plan start cpu events out ∧ machine.atOffset out stop ∧
      View machine.layout (machine.mem out) (nativeScalars machine.layout (machine.mem cpu)) result ∧
      Canonical result ∧
      PlanExecution machine.layout (plan.map Prod.fst) (machine.mem cpu) (machine.mem out) :=
  machine.run v single code atStart h.initial (by unfold nativeScalars; rw [← h.scalar_decode]; exact h.scalar) (encode_canonical _) eq

#print axioms fp2_reduced
#print axioms encode_canonical
#print axioms execute_append
#print axioms native_line
#print axioms native_point
#print axioms native_run

end Crypto.BlsMiller
