import Proofs.BlsG1Add.StandardMemory
import Proofs.BlsG1Add.Representation

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard

open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointInput readPoint decode)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (modulus)

theorem calculated (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ second i, inputValue l m second i < modulus) :
    ∃ result,
      runPlan BlsG1Double.Operation.residue (inputValue l m false) (inputValue l m true)
        (fun _ => none) Standard.stages = some result ∧ observed result = some (measurements l m) := by
  let p := decode (readPoint m l.first)
  let q := decode (readPoint m l.second)
  have fst := native_inputs l m false (canonical false)
  have snd := native_inputs l m true (canonical true)
  change fromFp ∘ pointInput p = inputValue l m false at fst
  change fromFp ∘ pointInput q = inputValue l m true at snd
  have obs := Standard.field_plan p q (fun _ => none)
  obtain ⟨work, ran, output⟩ := Option.bind_eq_some_iff.mp obs
  let encoded := fun i => (work i).map fromFp
  refine ⟨encoded, ?_, ?_⟩
  · rw [← fst, ← snd]
    change runPlan _ _ _ (fun i => (none : Option EthLib.Cryptography.Bls.Fp).map fromFp) Standard.stages = _
    rw [runPlan_map, ran]
    rfl
  · unfold observed at output ⊢
    cases h₂ : work 2 <;> cases h₃ : work 3 <;> cases h₄ : work 4 <;> cases h₅ : work 5 <;>
      cases h₁₂ : work 12 <;> cases h₁₃ : work 13 <;> cases h₁₄ : work 14 <;>
      simp_all [encoded, measurements, p, q]


end Crypto.BlsG1Add.Standard
