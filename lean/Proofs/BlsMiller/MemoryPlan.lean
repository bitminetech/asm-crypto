import Proofs.BlsMiller.Regions

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Crypto.BlsMiller

open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsG2Double (Pair)
open Crypto.BlsFp6Mul (reduced)

def slotValue (l : Layout) (m : Arm64.Memory) (k : Slot) : Pair :=
  (readFp2 m (l.slot k).base).values

def scalarValue (l : Layout) (m : Arm64.Memory) : Pair := (readFp2 m l.p).values

def eval (v : Pair) := residue v.1 v.2

theorem canonical (v : Pair) (op : Op) (a b : Pair) : reduced (eval v op a b) := by
  cases op with
  | add => exact BlsG2Double.residue_canonical .add a b
  | sub => exact BlsG2Double.residue_canonical .sub a b
  | mul => exact BlsG2Double.residue_canonical .mul a b
  | square => exact BlsG2Double.residue_canonical .mul a a
  | neg | scaleX | scaleY => exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

structure StageEffect (l : Layout) (s : Stage) (m n : Arm64.Memory) : Prop where
  fits : l.fits s.out
  writable : s.out.bank ≠ .affine
  output : slotValue l n s.out =
    eval (scalarValue l m) s.op (slotValue l m s.left) (slotValue l m s.right)
  frame : ∀ p, ¬l.spill.Contains p → ¬(l.slot s.out).Contains p → n.cells p = m.cells p

variable {l : Layout} {s : Stage} {m n : Arm64.Memory}

theorem StageEffect.keeps_scalar (h : StageEffect l s m n) (v : l.Valid) :
    readFp2 n l.p = readFp2 m l.p := by
  apply fp2_bytes_agree _ _ v.scalar
  intro p hit
  exact h.frame p (fun x => v.scalarSpill p ⟨x, hit⟩)
    (fun x => Layout.scalar_separate v h.fits h.writable p ⟨hit, x⟩)

theorem StageEffect.keeps_slot (h : StageEffect l s m n) (v : l.Valid)
    {k : Slot} (fit : l.fits k) (ne : k ≠ s.out) :
    readFp2 n (l.slot k).base = readFp2 m (l.slot k).base := by
  apply fp2_bytes_agree _ _ (Layout.slot_valid v fit)
  intro p hit
  exact h.frame p (fun x => Layout.spill_separate v fit p ⟨x, hit⟩)
    (fun x => Layout.separate v fit h.fits ne p ⟨hit, x⟩)

structure View (l : Layout) (m : Arm64.Memory) (p : Pair) (slots : Slot → Option Pair) : Prop where
  scalar : scalarValue l m = p
  read : ∀ k x, slots k = some x → l.fits k ∧ slotValue l m k = x

theorem StageEffect.updates (h : StageEffect l s m n) (v : l.Valid)
    {p a b : Pair} {slots : Slot → Option Pair} (view : View l m p slots)
    (left : slots s.left = some a) (right : slots s.right = some b) :
    View l n p (fun k => if k = s.out then some (eval p s.op a b) else slots k) := by
  refine ⟨?_, ?_⟩
  · exact (congrArg BlsFp2Add.Coefficients.values (h.keeps_scalar v)).trans view.scalar
  · intro k x present
    by_cases eq : k = s.out
    · subst k
      rw [if_pos rfl] at present
      refine ⟨h.fits, ?_⟩
      rw [h.output, view.scalar, (view.read _ _ left).2, (view.read _ _ right).2]
      exact Option.some.inj present
    · rw [if_neg eq] at present
      obtain ⟨fit, value⟩ := view.read k x present
      exact ⟨fit, (congrArg BlsFp2Add.Coefficients.values (h.keeps_slot v fit eq)).trans value⟩

inductive PlanExecution (l : Layout) : List Stage → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m : Arm64.Memory) : PlanExecution l [] m m
  | cons {s : Stage} {ss : List Stage} {m u n : Arm64.Memory}
      (step : StageEffect l s m u) (tail : PlanExecution l ss u n) :
      PlanExecution l (s :: ss) m n

variable {ss : List Stage}

theorem PlanExecution.values (steps : PlanExecution l ss m n) (v : l.Valid)
    {p : Pair} {slots result : Slot → Option Pair}
    (view : View l m p slots) (computed : execute (eval p) ss slots = some result) :
    View l n p result := by
  induction steps generalizing slots with
  | nil =>
    have same : slots = result := Option.some.inj computed
    exact same ▸ view
  | @cons s tail m u n step rest ih =>
    cases left : slots s.left with
    | none => simp [execute, left] at computed
    | some a =>
      cases right : slots s.right with
      | none => simp [execute, left, right] at computed
      | some b =>
        exact ih (step.updates v view left right) (by simpa [execute, left, right] using computed)

theorem PlanExecution.append {us : List Stage} {u : Arm64.Memory}
    (first : PlanExecution l ss m u) (second : PlanExecution l us u n) :
    PlanExecution l (ss ++ us) m n := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

theorem PlanExecution.outside (steps : PlanExecution l ss m n) (v : l.Valid)
    (p : Word) (spill : ¬l.spill.Contains p)
    (other : ∀ b, b ≠ .affine → ¬(l.bank b).Contains p) : n.cells p = m.cells p := by
  induction steps with
  | nil => rfl
  | cons step _ ih =>
    exact ih.trans (step.frame p spill (fun hit => other _ step.writable (Layout.inside v step.fits p hit)))

theorem PlanExecution.untouched (steps : PlanExecution l ss m n) (v : l.Valid)
    {k : Slot} (fit : l.fits k) (skip : ∀ s ∈ ss, k ≠ s.out) :
    readFp2 n (l.slot k).base = readFp2 m (l.slot k).base := by
  induction steps with
  | nil => rfl
  | cons step _ ih =>
    exact (ih (fun s hs => skip s (List.mem_cons_of_mem _ hs))).trans
      (step.keeps_slot v fit (skip _ (List.mem_cons_self ..)))

#print axioms canonical
#print axioms StageEffect.keeps_scalar
#print axioms StageEffect.keeps_slot
#print axioms StageEffect.updates
#print axioms PlanExecution.values
#print axioms PlanExecution.append
#print axioms PlanExecution.outside
#print axioms PlanExecution.untouched

end Crypto.BlsMiller
