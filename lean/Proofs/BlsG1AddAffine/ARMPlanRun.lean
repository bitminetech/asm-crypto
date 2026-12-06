import Proofs.BlsG1AddAffine.ARMRunSite

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.ARM64

open Crypto.BlsG1Double (Operation)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (modulus)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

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

private theorem read_canonical {first : Fin 3 → Nat} {second : Fin 2 → Nat} {work : Fin 13 → Option Nat}
    (fp : ∀ i, first i < modulus) (sp : ∀ i, second i < modulus) (tmp : WorkCanonical work)
    {operand : Operand} {x : Nat} (read : operand.read first second work = some x) : x < modulus := by
  cases operand with
  | first i => exact (Option.some.inj read) ▸ fp i
  | second i => exact (Option.some.inj read) ▸ sp i
  | temporary i => exact tmp i x read

inductive StagesReplay (base : Word) (initial : Arm64.State) : List (Stage × Nat) → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s) : StagesReplay base initial [] s [] s
  | cons {stage : Stage} {offset : Nat} {tail : List (Stage × Nat)} {s out : Arm64.State}
      {head rest : List InstructionObservation}
      (location : AtWrapper base initial s (offset-12))
      (enough : 12 ≤ offset)
      (step : StageReplay base stage offset s head)
      (later : StagesReplay base initial tail (childOutput stage offset s) rest out) :
      StagesReplay base initial ((stage, offset) :: tail) s (head ++ rest) out

theorem run_plan {base : Word} (c : Invocation base)
    {plan : List (Stage × Nat)} {s : Arm64.State} {offset finish : Nat} {first : Fin 3 → Nat} {second : Fin 2 → Nat}
    {work result : Fin 13 → Option Nat}
    (code : checkedSites plan offset finish = true) (atStart : AtWrapper base c.cpu s offset)
    (view : View (layout c.cpu) s.mem first second work)
    (firstCanonical : ∀ i, first i < modulus) (secondCanonical : ∀ i, second i < modulus) (temps : WorkCanonical work)
    (calculated : runPlan BlsG1Double.Operation.residue first second work (plan.map Prod.fst) = some result) :
    ∃ out trace, LinkedExecution base s trace out ∧ StagesReplay base c.cpu plan s trace out ∧
      AtWrapper base c.cpu out finish ∧ View (layout c.cpu) out.mem first second result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) s.mem out.mem := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = finish := beq_iff_eq.mp code
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s, [], .nil _ atStart.live, .nil _, same ▸ atStart, resultSame ▸ view, .nil _⟩
  | cons site tail ih =>
    obtain ⟨stage, site⟩ := site
    simp only [checkedSites, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at code
    obtain ⟨⟨⟨⟨address, fits⟩, grant⟩, linked⟩, cont⟩ := code
    have start : site-12 = offset := by omega
    cases a : stage.left.read first second work with
    | none => simp [runPlan, a] at calculated
    | some x =>
      cases b : stage.right.read first second work with
      | none => simp [runPlan, a, b] at calculated
      | some y =>
        have lv : operandValue (layout c.cpu) s.mem stage.left < modulus := by
          rw [view.read a]; exact read_canonical firstCanonical secondCanonical temps a
        have rv : operandValue (layout c.cpu) s.mem stage.right < modulus := by
          rw [view.read b]; exact read_canonical firstCanonical secondCanonical temps b
        obtain ⟨head, run, step, effect, next⟩ :=
          one_stage c stage (start.symm ▸ atStart) (by omega) fits (start.symm ▸ grant) linked lv rv
        have visible := effect.updates_view view (layout_valid c) a b
        have newTemps : WorkCanonical (fun i => if i = stage.output then some (stage.operation.residue x y) else work i) := by
          intro i n recorded
          dsimp only at recorded
          by_cases here : i = stage.output
          · rw [if_pos here] at recorded
            rw [← Option.some.inj recorded]
            exact stage.operation.residue_canonical x y
          · rw [if_neg here] at recorded
            exact temps i n recorded
        obtain ⟨out, rest, tailRun, structureRun, final, outputView, writes⟩ :=
          ih cont next visible newTemps (by simpa [runPlan, a, b] using calculated)
        exact ⟨out, head ++ rest, run.append tailRun, .cons (start.symm ▸ atStart) (by omega) step structureRun, final, outputView, .cons effect writes⟩

end Crypto.BlsG1AddAffine.ARM64
