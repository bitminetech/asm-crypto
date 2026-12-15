import Proofs.BlsG2Add.ARMRunSite
import Proofs.BlsG2Double.Curve

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Add.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (Pair residue)
open Crypto.BlsG2Double (residue_canonical)
open Crypto.BlsFp6Mul (reduced)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def projectionSites : List (Stage × Nat) := sites.take projections.length

def genericSites : List (Stage × Nat) := sites.drop projections.length

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], offset, finish => offset == finish
  | (stage, site) :: tail, offset, finish =>
    (site == offset + 4 * (arguments stage).length) && decide (site < 2^64) && (site % 4 == 0) && checkStraightLine program offset (arguments stage) &&
      decide (decodeAt program site = some (call stage site)) && decide stage.fresh && checkedSites tail (site+4) finish

theorem exact_sites :
    checkedSites projectionSites 44 164 = true ∧ checkedSites genericSites 492 816 = true := by decide +kernel

theorem exact_plan :
    projectionSites.map Prod.fst = projections ∧ genericSites.map Prod.fst = generic := by decide +kernel

def WorkCanonical (work : Fin 11 → Option Pair) : Prop := ∀ i x, work i = some x → reduced x

private theorem read_canonical {first second : Fin 3 → Pair} {work : Fin 11 → Option Pair}
    (fp : ∀ i, reduced (first i)) (sp : ∀ i, reduced (second i)) (tmp : WorkCanonical work)
    {operand : Operand} {x : Pair} (read : operand.read first second work = some x) : reduced x := by
  cases operand with
  | first i => exact (Option.some.inj read) ▸ fp i
  | second i => exact (Option.some.inj read) ▸ sp i
  | temporary i => exact tmp i x read

inductive StagesReplay (base : Word) (initial : Arm64.State) : List (Stage × Nat) → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s) : StagesReplay base initial [] s [] s
  | cons {stage : Stage} {offset : Nat} {tail : List (Stage × Nat)} {s out : Arm64.State}
      {head rest : List InstructionObservation}
      (location : AtWrapper base initial s (offset - 4 * (arguments stage).length))
      (enough : 4 * (arguments stage).length ≤ offset)
      (step : StageReplay base stage offset s head)
      (later : StagesReplay base initial tail (operationOutput base stage offset s) rest out) :
      StagesReplay base initial ((stage, offset) :: tail) s (head ++ rest) out

theorem run_plan {base : Word} (c : Invocation base) (baseAligned : base.toNat % 4 = 0)
    {plan : List (Stage × Nat)} {s : Arm64.State} {offset finish : Nat} {first second : Fin 3 → Pair}
    {work result : Fin 11 → Option Pair}
    (code : checkedSites plan offset finish = true) (atStart : AtWrapper base c.cpu s offset)
    (view : View (layout c.cpu) s.mem first second work)
    (canonicalFirst : ∀ i, reduced (first i)) (canonicalSecond : ∀ i, reduced (second i)) (temps : WorkCanonical work)
    (calculated : runPlan residue first second work (plan.map Prod.fst) = some result) :
    ∃ out trace, LinkedExecution base s trace out ∧ StagesReplay base c.cpu plan s trace out ∧
      AtWrapper base c.cpu out finish ∧ View (layout c.cpu) out.mem first second result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) s.mem out.mem ∧ WorkCanonical result := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = finish := beq_iff_eq.mp code
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s, [], .nil _ atStart.live, .nil _, same ▸ atStart, resultSame ▸ view, .nil _,resultSame ▸ temps⟩
  | cons site tail ih =>
    obtain ⟨stage, site⟩ := site
    simp only [checkedSites, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at code
    obtain ⟨⟨⟨⟨⟨⟨address, fits⟩, aligned⟩, grant⟩, linked⟩, fresh⟩, cont⟩ := code
    have start : site - 4 * (arguments stage).length = offset := by omega
    cases a : stage.left.read first second work with
    | none => simp [runPlan, a] at calculated
    | some x =>
      cases b : stage.right.read first second work with
      | none => simp [runPlan, a, b] at calculated
      | some y =>
        have lv : reduced (operandValue (layout c.cpu) s.mem stage.left) := by
          rw [view.read a]; exact read_canonical canonicalFirst canonicalSecond temps a
        have rv : reduced (operandValue (layout c.cpu) s.mem stage.right) := by
          rw [view.read b]; exact read_canonical canonicalFirst canonicalSecond temps b
        obtain ⟨head, run, step, effect, next⟩ :=
          one_stage c baseAligned stage (start.symm ▸ atStart) (by omega) fits aligned (start.symm ▸ grant) linked fresh lv rv
        have visible := effect.updates_view view (layout_valid c) a b
        have newTemps : WorkCanonical (fun i => if i = stage.output then some (residue stage.operation x y) else work i) := by
          intro i n recorded
          dsimp only at recorded
          by_cases here : i = stage.output
          · rw [if_pos here] at recorded
            rw [← Option.some.inj recorded]
            exact residue_canonical stage.operation x y
          · rw [if_neg here] at recorded
            exact temps i n recorded
        obtain ⟨out, rest, tailRun, structureRun, final, outputView, writes, finalCanonical⟩ :=
          ih cont next visible newTemps (by simpa [runPlan, a, b] using calculated)
        exact ⟨out, head ++ rest, run.append tailRun, .cons (start.symm ▸ atStart) (by omega) step structureRun, final, outputView, .cons effect writes, finalCanonical⟩

end Crypto.BlsG2Add.ARM64
