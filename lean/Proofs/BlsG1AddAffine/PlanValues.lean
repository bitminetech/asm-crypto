import Proofs.BlsG1AddAffine.Representation

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.PlanValues

open Crypto.BlsG1Double (Operation pointValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldValue)

def WorkCanonical (work : Fin 13 → Option Nat) : Prop := ∀ i x, work i = some x → x < modulus

theorem work_canonical_after {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {work result : Fin 13 → Option Nat} {plan : List Stage}
    (canonical : WorkCanonical work)
    (run : runPlan Operation.residue first second work plan = some result) :
    WorkCanonical result := by
  induction plan generalizing work with
  | nil => exact (Option.some.inj run) ▸ canonical
  | cons stage rest ih =>
    unfold runPlan at run
    split at run
    · rename_i lhs rhs _ _
      apply ih _ run
      intro i value set
      dsimp only at set
      by_cases same : i = stage.output
      · rw [if_pos same] at set
        exact (Option.some.inj set) ▸ stage.operation.residue_canonical lhs rhs
      · rw [if_neg same] at set
        exact canonical i value set
    · contradiction

theorem projection_slots {l : Layout} {m : Arm64.Memory} {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {w : Fin 13 → Option Nat} (v : View l m first second w) {uv : Nat × Nat}
    (values : projected w = some uv) :
    temporaryValue l m 1 = uv.1 ∧ temporaryValue l m 2 = uv.2 := by
  unfold projected at values
  cases h₁ : w 1 <;> cases h₂ : w 2 <;> simp only [h₁,h₂,Bind.bind,Option.bind,Pure.pure,reduceCtorEq] at values
  rename_i u v_
  have pair : (u,v_) = uv := Option.some.inj values
  rw [← pair]
  exact ⟨v.initialized _ _ h₁,v.initialized _ _ h₂⟩

theorem polynomial_slots {l : Layout} {m : Arm64.Memory} {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {w : Fin 13 → Option Nat} (v : View l m first second w) {out : Nat × Nat × Nat}
    (values : result w = some out) : pointValue m (l.work+480#64) = out := by
  unfold result at values
  cases hX : w 10 <;> cases hY : w 11 <;> cases hZ : w 12 <;>
    simp only [hX,hY,hZ,Bind.bind,Option.bind,Pure.pure,reduceCtorEq] at values
  rename_i x y z
  have answer : (x,y,z) = out := Option.some.inj values
  rw [← answer]
  have xValue := v.initialized _ _ hX
  have yValue := v.initialized _ _ hY
  have zValue := v.initialized _ _ hZ
  change fieldValue m (l.work+480#64) = x at xValue
  change fieldValue m (l.work+528#64) = y at yValue
  change fieldValue m (l.work+576#64) = z at zValue
  unfold pointValue
  rw [BitVec.add_assoc, BitVec.add_assoc]
  exact Prod.ext xValue (Prod.ext yValue zValue)

end Crypto.BlsG1AddAffine.PlanValues
