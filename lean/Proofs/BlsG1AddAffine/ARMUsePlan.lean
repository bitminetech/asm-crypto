import Proofs.BlsG1AddAffine.ARMStart
import Proofs.BlsG1AddAffine.Representation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (Operation pointValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp12Conjugate (slices_disjoint)

abbrev firstValues (s : State) := inputValue (layout s) s.mem false
abbrev secondValues (s : State) := inputValue (layout s) s.mem true

theorem captures_view {base : Word} (c : Invocation base) :
    View (layout c.cpu) (captured c.cpu).mem (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) :=
  ⟨capture_keeps_inputs c false,capture_keeps_inputs c true,fun _ _ impossible => nomatch impossible⟩

theorem projection_slots {l : Layout} {s : State} {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {w : Fin 13 → Option Nat} (v : View l s.mem first second w) {uv : Nat × Nat}
    (values : projected w = some uv) :
    temporaryValue l s.mem 1 = uv.1 ∧ temporaryValue l s.mem 2 = uv.2 := by
  unfold projected at values
  cases h₁ : w 1 <;> cases h₂ : w 2 <;> simp only [h₁,h₂,Bind.bind,Option.bind,Pure.pure,reduceCtorEq] at values
  rename_i u v_
  have pair : (u,v_) = uv := Option.some.inj values
  rw [← pair]
  exact ⟨v.initialized _ _ h₁,v.initialized _ _ h₂⟩

theorem polynomial_slots {l : Layout} {s : State} {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {w : Fin 13 → Option Nat} (v : View l s.mem first second w) {out : Nat × Nat × Nat}
    (values : result w = some out) : pointValue s.mem (l.work+480#64) = out := by
  unfold result at values
  cases hX : w 10 <;> cases hY : w 11 <;> cases hZ : w 12 <;>
    simp only [hX,hY,hZ,Bind.bind,Option.bind,Pure.pure,reduceCtorEq] at values
  rename_i x y z
  have answer : (x,y,z) = out := Option.some.inj values
  rw [← answer]
  have xValue := v.initialized _ _ hX
  have yValue := v.initialized _ _ hY
  have zValue := v.initialized _ _ hZ
  change fieldValue s.mem (l.work+480#64) = x at xValue
  change fieldValue s.mem (l.work+528#64) = y at yValue
  change fieldValue s.mem (l.work+576#64) = z at zValue
  unfold pointValue
  rw [BitVec.add_assoc, BitVec.add_assoc]
  exact Prod.ext xValue (Prod.ext yValue zValue)

theorem run_projections {base : Word} (c : Invocation base) {s : State}
    (before : AtWrapper base c.cpu s 192)
    (initial : View (layout c.cpu) s.mem (firstValues c.cpu) (secondValues c.cpu) (fun _ => none)) :
    ∃ out events work, LinkedExecution base s events out ∧
      StagesReplay base c.cpu projectionSites s events out ∧ AtWrapper base c.cpu out 256 ∧
      View (layout c.cpu) out.mem (firstValues c.cpu) (secondValues c.cpu) work ∧
      PlanExecution (layout c.cpu) projectionStages s.mem out.mem ∧
      runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) projectionStages = some work ∧
      projected work = some (projectionValues (layout c.cpu) c.cpu.mem) := by
  obtain ⟨work,ran,projectedValue⟩ := projection_plan (layout c.cpu) c.cpu.mem c.canonical
  have checked := exact_sites.1
  have order := exact_sites.2.1
  have ⟨out,ev,path,walk,next,visible,effect⟩ := run_plan c (result := work) checked before initial
    (c.canonical false) (c.canonical true) (by intro i x impossible; cases impossible) (by rwa [order])
  rw [order] at effect
  exact ⟨out,ev,work,path,walk,next,visible,effect,ran,projectedValue⟩

theorem run_generic {base : Word} (c : Invocation base) {s : State} {work : Fin 13 → Option Nat}
    (before : AtWrapper base c.cpu s 548)
    (initial : View (layout c.cpu) s.mem (firstValues c.cpu) (secondValues c.cpu) work)
    (projection : runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu)
        (fun _ => none) projectionStages = some work) :
    ∃ out events, LinkedExecution base s events out ∧
      StagesReplay base c.cpu genericSites s events out ∧ AtWrapper base c.cpu out 884 ∧
      PlanExecution (layout c.cpu) genericStages s.mem out.mem ∧
      pointValue out.mem ((layout c.cpu).work+480#64) = genericValues (layout c.cpu) c.cpu.mem := by
  obtain ⟨final,calculated,value⟩ := generic_plan (layout c.cpu) c.cpu.mem c.canonical
  rw [runPlan_append, projection] at calculated
  have suffix : runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu) work genericStages = some final := calculated
  have canonical : WorkCanonical work := work_canonical_after (by intro _ _ none; cases none) projection
  have order := exact_sites.2.2.2
  have ⟨out,ev,path,walk,next,visible,effect⟩ := run_plan c (result := final) exact_sites.2.2.1 before initial
    (c.canonical false) (c.canonical true) canonical (by rwa [order])
  rw [order] at effect
  exact ⟨out,ev,path,walk,next,effect,polynomial_slots visible value⟩

theorem saved_outside_work {base : Word} (c : Invocation base) (p : Word)
    (held : (savedRegion c.cpu).Contains p) : ¬(workRegion (layout c.cpu)).Contains p := by
  intro hit
  rw [work_slice] at hit
  rw [saved_slice] at held
  exact slices_disjoint _ 608 624 1232 96 c.stackValid (by decide)
    (by change _ ≤ 1328; decide) (by decide) (by decide) p ⟨hit,held⟩

theorem saved_outside_spill {base : Word} (c : Invocation base) (p : Word)
    (held : (savedRegion c.cpu).Contains p) : ¬(layout c.cpu).spill.Contains p := by
  intro hit
  rw [spill_slice] at hit
  rw [saved_slice] at held
  exact slices_disjoint _ 576 32 1232 96 c.stackValid (by decide)
    (by change _ ≤ 1328; decide) (by decide) (by decide) p ⟨hit,held⟩

theorem stages_keep_saved {base : Word} (c : Invocation base) {plan : List Stage} {start finish : Arm64.Memory}
    (run : PlanExecution (layout c.cpu) plan start finish) (p : Word)
    (saved : (savedRegion c.cpu).Contains p) : finish.cells p = start.cells p :=
  run.outside (layout_valid c) p (saved_outside_spill c p saved) (saved_outside_work c p saved)

end Crypto.BlsG1AddAffine.ARM64
