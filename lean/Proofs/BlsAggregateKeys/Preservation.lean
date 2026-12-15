import Proofs.BlsAggregateKeys.Placement
import Proofs.BlsAggregateKeys.Operands

namespace Crypto.BlsAggregateKeys

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (pointValue pointRegion coordinates)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)
open Arm64 (Memory)

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

theorem point_agrees (a b : Arm64.Memory) (p : Word) (valid : (pointRegion p).Valid)
    (same : ∀ x, (pointRegion p).Contains x → a.cells x = b.cells x) :
    pointValue a p = pointValue b p := by
  have field (i : Fin 3) : fieldValue a (p+BitVec.ofNat 64 (48*(Fin.val i))) =
      fieldValue b (p+BitVec.ofNat 64 (48*(Fin.val i))) := by
    have bound : 48*(Fin.val i)+48 ≤ 144 := by have := i.isLt; omega
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ (slice_valid _ _ _ valid bound (by decide))
    intro x hit
    exact same x (slice_inside _ _ _ valid bound (by decide) x hit)
  have low := field 0
  change fieldValue a (p+0#64) = fieldValue b (p+0#64) at low
  rw [BitVec.add_zero] at low
  exact Prod.ext low (Prod.ext (field 1) (field 2))

/-- Between the prologue and the first output store, both the callee scratch
    space and the caller's workspace can change. The saved registers cannot. -/
def Preserves (f : Stack) (m t : Memory) :=
  ∀ a, ¬f.callee.Contains a → ¬f.workspace.Contains a → t.cells a = m.cells a

variable {f : Stack} {m s t : Memory} {h : Header} {out one : Region}

theorem Preserves.refl (f : Stack) (m : Memory) : Preserves f m m := fun _ _ _ => rfl

theorem Preserves.trans (a : Preserves f m s) (b : Preserves f s t) : Preserves f m t :=
  fun x c w => (b x c w).trans (a x c w)

theorem Preserves.outside (p : Preserves f m t) (g : f.Good) (x : Word)
    (away : ¬f.area.Contains x) : t.cells x = m.cells x :=
  p x (fun hit => away (g.inside 0 f.child (by unfold Stack.bytes;omega) x hit))
    (fun hit => away (g.inside _ _ g.workspace_fits x hit))

theorem Preserves.saved (p : Preserves f m t) (g : f.Good) (x : Word)
    (hit : f.savedArea.Contains x) : t.cells x = m.cells x := by
  have disjoint : f.callee.Disjoint f.savedArea := by
    have := g.fits
    exact g.separate _ _ _ _ (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)
  exact p x (fun c => disjoint x ⟨c,hit⟩) (fun w => g.workspace_saved x ⟨w,hit⟩)

theorem Stack.Good.acc_inside (g : f.Good) :
    ∀ x, (pointRegion f.low).Contains x → f.workspace.Contains x := by
  simpa [pointRegion] using (g.window 0 144 (by decide)).2

theorem Stack.Good.acc_point (g : f.Good) : (pointRegion f.low).Disjoint f.point := by
  have := g.fits
  have sep : f.accumulator.Disjoint f.point := g.separate _ _ _ _ (by omega) (by unfold Stack.bytes;omega)
  rw [Stack.accumulator_eq] at sep
  exact sep

theorem Preserves.accumulator (g : f.Good)
    (change : ∀ x, ¬(pointRegion f.low).Contains x → t.cells x = s.cells x) :
    Preserves f s t :=
  fun x _ away => change x (fun hit => away (g.acc_inside x hit))

theorem Preserves.validate (g : f.Good)
    (change : ∀ x, ¬f.callee.Contains x → ¬f.point.Contains x → t.cells x = s.cells x) :
    Preserves f s t ∧ pointValue t f.low = pointValue s f.low := by
  have val : (pointRegion f.low).Valid := by
    simpa [pointRegion] using (g.window 0 144 (by decide)).1
  exact ⟨fun x c w => change x c (fun hit => w (g.point_inside _ hit)),
    point_agrees t s f.low val (fun x hit => change x
      (fun c => g.callee_workspace x ⟨c,g.acc_inside _ hit⟩)
      (fun k => g.acc_point x ⟨hit,k⟩))⟩

theorem Preserves.add (g : f.Good) (slot : Nat) (order : 240 ≤ slot)
    (fit : slot + 144 + f.saved ≤ f.caller)
    (change : ∀ x, ¬f.callee.Contains x → ¬(f.result slot).Contains x → t.cells x = s.cells x) :
    Preserves f s t :=
  fun x c w => change x c (fun hit => w ((g.result_separate slot order fit).2.2 _ hit))

structure Saved (f : Stack) (m s : Memory) : Prop where
  frame : ∀ p, ¬f.savedArea.Contains p → s.cells p = m.cells p

theorem Saved.outside (r : Saved f m s) (g : f.Good) (x : Word)
    (away : ¬f.area.Contains x) : s.cells x = m.cells x := by
  apply r.frame
  intro hit
  have := g.fits
  exact away (g.inside (f.bytes - f.saved) f.saved (by unfold Stack.bytes;omega) x hit)

theorem Saved.input (r : Saved f m s) (v : Placement f h out one) (p : Preserves f s t)
    (x : Word) (hit : h.region.Contains x) : t.cells x = m.cells x := by
  have away := fun live => v.keysStack x ⟨hit,live⟩
  exact (p.outside v.good x away).trans (r.outside v.good x away)

theorem Saved.pool (r : Saved f m s) (v : Placement f h out one)
    (lit : literal m one.base) : literal s one.base := by
  unfold literal
  refine Eq.trans ?_ lit
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply read_field_agree _ v.poolValid
  have eq : fieldRegion one.base = one := by unfold fieldRegion;rw [← v.poolSize]
  rw [eq]
  exact fun x hit => r.outside v.good x (fun live => v.poolStack x ⟨hit,live⟩)

theorem Saved.start (r : Saved f m s) (v : Placement f h out one)
    (lit : literal m one.base) (init : t = install s f.low one.base) :
    Preserves f s t ∧ pointValue t f.low = coordinates (G1.zero : G1 Fp) := by
  rw [init]
  exact ⟨Preserves.accumulator v.good (install_outside _ _ _ v.acc.1),
    installed v.acc.1 v.poolValid v.acc.2 (r.pool v lit)⟩

end Crypto.BlsAggregateKeys
