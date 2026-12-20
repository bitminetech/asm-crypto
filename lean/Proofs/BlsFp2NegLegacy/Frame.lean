import Proofs.BlsFp2NegLegacy.Lanes
import Proofs.BlsFp12Conjugate.Fp6Memory

set_option autoImplicit false
namespace Crypto.BlsFp2NegLegacy
open Crypto.X25519.Add (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (words_agree)

structure Frame (m : Arm64.Memory) (stack : Region) (tmp src dst table : Word)
    : Prop extends Layout m tmp src dst table where
  stackValid : stack.Valid
  stackInput : stack.Disjoint (fieldRegion src)
  stackOutput : stack.Disjoint (fieldRegion dst)
  stackTable : stack.Disjoint (block table)

variable {m n : Arm64.Memory} {stack : Region} {tmp src dst table : Word}

theorem Frame.after_entry (h : Frame m stack tmp src dst table)
    (unchanged : ∀ p, ¬stack.Contains p → n.cells p = m.cells p) :
    Layout n tmp src dst table ∧ readCoefficients n src = readCoefficients m src := by
  have reads (high : Bool) : readWords n (lane src high) = readWords m (lane src high) := by
    apply words_agree _ _ (lane_valid h.input high)
    intro p inside
    exact unchanged p (fun hit => lane_apart h.input h.stackInput high p ⟨hit, inside⟩)
  have input : readCoefficients n src = readCoefficients m src :=
    congrArg₂ Coefficients.mk (reads false) (reads true)
  have tableEq : readWords n table = readWords m table := by
    apply words_agree _ _ h.constants
    intro p inside
    exact unchanged p (fun hit => h.stackTable p ⟨hit, inside⟩)
  exact ⟨{h.toLayout with bound := input.symm ▸ h.bound, pool := tableEq.trans h.pool}, input⟩

open Crypto.BlsFp12Conjugate (slice slice_inside)

theorem outside_lane {p dst : Word} (valid : (fieldRegion dst).Valid)
    (away : ¬(fieldRegion dst).Contains p) (high : Bool) :
    ¬(block (lane dst high)).Contains p := by
  intro hit
  apply away
  cases high
  · apply slice_inside _ 0 48 valid (by change 0 + 48 ≤ 96; decide) (by decide) p
    simpa [slice, fieldRegion, block, lane] using hit
  · exact slice_inside _ 48 48 valid (by change 48 + 48 ≤ 96; decide) (by decide) p hit

end Crypto.BlsFp2NegLegacy
