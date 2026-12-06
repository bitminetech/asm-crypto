import Proofs.BlsG1Add.MemoryPlan
import Proofs.BlsG1Add.Select
import Proofs.BlsG1Double.Representation

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add

open Crypto.BlsG1Double (coordinates pointInput readPoint decode)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (modulus)

def inputsOf (l : Layout) (second : Bool) : BlsG1Double.Layout :=
  ⟨source l second, l.destination, l.work, l.spill⟩

theorem native_inputs (l : Layout) (m : Arm64.Memory) (second : Bool)
    (canonical : ∀ i, inputValue l m second i < modulus) :
    fromFp ∘ pointInput (decode (readPoint m (source l second))) = inputValue l m second :=
  BlsG1Double.native_inputs (inputsOf l second) m canonical

theorem source_canonical (l : Layout) (m : Arm64.Memory) (second : Bool)
    (canonical : ∀ i, inputValue l m second i < modulus) :
    BlsG1Neg.Valid (readPoint m (source l second)) :=
  BlsG1Double.input_canonical (inputsOf l second) m canonical

def measurements (l : Layout) (m : Arm64.Memory) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let p := decode (readPoint m l.first)
  let q := decode (readPoint m l.second)
  (fromFp (project p q).u1, fromFp (project p q).u2,
   fromFp (project p q).s1, fromFp (project p q).s2,
   fromFp (polynomial p q).x, fromFp (polynomial p q).y, fromFp (polynomial p q).z)

theorem calculated (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ second i, inputValue l m second i < modulus) :
    ∃ result,
      runPlan BlsG1Double.Operation.residue (inputValue l m false) (inputValue l m true)
        (fun _ => none) stages = some result ∧ observed result = some (measurements l m) := by
  let p := decode (readPoint m l.first)
  let q := decode (readPoint m l.second)
  have fst := native_inputs l m false (canonical false)
  have snd := native_inputs l m true (canonical true)
  change fromFp ∘ pointInput p = inputValue l m false at fst
  change fromFp ∘ pointInput q = inputValue l m true at snd
  have obs := field_plan p q (fun _ => none)
  obtain ⟨work, ran, output⟩ := Option.bind_eq_some_iff.mp obs
  let encoded := fun i => (work i).map fromFp
  refine ⟨encoded, ?_, ?_⟩
  · rw [← fst, ← snd]
    change runPlan _ _ _ (fun i => (none : Option EthLib.Cryptography.Bls.Fp).map fromFp) stages = _
    rw [runPlan_map, ran]
    rfl
  · unfold observed at output ⊢
    cases h₂ : work 2 <;> cases h₃ : work 3 <;> cases h₄ : work 4 <;> cases h₅ : work 5 <;>
      cases h₁₂ : work 12 <;> cases h₁₃ : work 13 <;> cases h₁₄ : work 14 <;>
      simp_all [encoded, measurements, p, q]

end Crypto.BlsG1Add
