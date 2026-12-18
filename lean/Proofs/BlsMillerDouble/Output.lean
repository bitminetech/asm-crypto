import Proofs.BlsMillerDouble.Native
import Proofs.BlsMiller.Copy

set_option autoImplicit false
namespace Crypto.BlsMillerDouble

open Crypto.BlsMiller
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsG2Add (memory_point_agrees)

variable {l : Layout} {m n out : Arm64.Memory}

/-- No writes are required at infinity. Otherwise only the Z slot
    changes between the arithmetic calls and the register restores. -/
structure Finish (l : Layout) (infinite : Bool) (n out : Arm64.Memory) : Prop where
  unchanged : infinite = true → out = n
  copy : infinite = false → Copied n out (l.work + 672#64) (l.t + 192#64) 12
  frame : ∀ p, ¬(l.slot .z).Contains p → out.cells p = n.cells p

theorem Finish.point {flag : Bool} (v : l.Valid) (f : Finish l flag n out) :
    pointValue out l.t = pending l n (if flag then .z else .w7) := by
  cases flag with
  | true => rw [f.unchanged rfl]; rfl
  | false =>
    have preserve (k : Slot) (fit : l.fits k) (diff : k ≠ .z) :
        readFp2 out (l.slot k).base = readFp2 n (l.slot k).base := by
      apply fp2_bytes_agree _ _ (Layout.slot_valid v fit)
      intro p hit
      exact f.frame p (fun h => Layout.separate v fit (b := .z)
        (by change 192 + 96 ≤ 288; decide) diff p ⟨hit, h⟩)
    have x := preserve .x (by change 0 + 96 ≤ 288; decide) (by decide)
    change readFp2 out (l.t + 0#64) = readFp2 n (l.t + 0#64) at x
    rw [BitVec.add_zero] at x
    have y : readFp2 out (l.t + 96#64) = readFp2 n (l.t + 96#64) :=
      preserve .y (by change 96 + 96 ≤ 288; decide) (by decide)
    unfold pointValue
    rw [x, y, (f.copy rfl).first (by decide)]
    rfl

theorem written_result (v : l.Valid) (dbl : l.addition = false) (h : Inputs l m)
    (steps : PlanExecution l (stages (infinity l m)) m n) (f : Finish l (infinity l m) n out) :
    pointValue out l.line = (result l m).line ∧ pointValue out l.t = (result l m).point := by
  obtain ⟨line, state⟩ := native_result dbl v h steps
  refine ⟨?_, (f.point v).trans state⟩
  apply Eq.trans _ line
  apply memory_point_agrees (v.valid .line)
  intro p hit
  exact f.frame p (fun hz => v.disjoint .line .state (by decide) p
    ⟨hit, Layout.inside v (k := .z) (by change 192 + 96 ≤ 288; decide) p hz⟩)

#print axioms Finish.point
#print axioms written_result

end Crypto.BlsMillerDouble
