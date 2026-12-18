import Proofs.BlsAggregate.Memory
import Proofs.BlsAggregate.Cursor

namespace Crypto.BlsAggregate

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)
open Arm64 (Memory)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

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

theorem Stack.Good.buffer_region (g : f.Good) (right : Bool) :
    (pointRegion (f.address right)).Valid := by
  have valid := g.buffer_valid right
  rw [Stack.buffer_eq] at valid
  exact valid

theorem Preserves.child (g : f.Good)
    (change : ∀ x, ¬f.callee.Contains x → t.cells x = s.cells x) :
    Preserves f s t ∧ ∀ (x : Word), f.workspace.Contains x → t.cells x = s.cells x :=
  ⟨fun x c _ => change x c,fun x w => change x (fun c => g.callee_workspace x ⟨c,w⟩)⟩

theorem Preserves.parse (g : f.Good) {side : Bool} {p : G2} (acc : Holds s (f.address side) p)
    (change : ∀ x, ¬f.callee.Contains x → ¬f.point.Contains x → t.cells x = s.cells x) :
    Preserves f s t ∧ Holds t (f.address side) p := by
  refine ⟨fun x c w => change x c (fun hit => w (g.point_inside _ hit)),
    acc.preserve (g.buffer_region side) ?_⟩
  intro x h
  have hit : (f.buffer side).Contains x := by rw [Stack.buffer_eq];exact h
  exact change x (fun c => g.callee_workspace x ⟨c,g.buffer_inside side x hit⟩)
    (fun temp => g.point_buffer side x ⟨temp,hit⟩)

theorem Preserves.add (g : f.Good) (side : Bool)
    (change : ∀ x, ¬f.callee.Contains x → ¬(f.buffer side).Contains x → t.cells x = s.cells x) :
    Preserves f s t :=
  fun x c w => change x c (fun hit => w (g.buffer_inside side x hit))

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
  have away := fun live => v.listStack x ⟨hit,live⟩
  exact (p.outside v.good x away).trans (r.outside v.good x away)

theorem Saved.pool (r : Saved f m s) (v : Placement f h out one)
    (lit : literal m one.base) : literal s one.base := by
  unfold literal
  refine Eq.trans ?_ lit
  apply congrArg Crypto.BlsFpNeg.Words.bytes
  apply read_field_agree _ v.poolValid
  have eq : fieldRegion one.base = one := by unfold fieldRegion;rw [← v.poolSize]
  rw [eq]
  exact fun x hit => r.outside v.good x (fun live => v.poolStack x ⟨hit,live⟩)

theorem Saved.start (r : Saved f m s) (v : Placement f h out one)
    (lit : literal m one.base) (init : t = infinityStores s f.low one.base) :
    Preserves f s t ∧ Holds t (f.address false) G1.zero := by
  rw [init]
  exact ⟨fun x _ w => installed_outside v x w,installed v (r.pool v lit)⟩

theorem Saved.read {i : Nat} {k : BLSSignature} {tail : Signatures}
    (r : Saved f m s) (v : Placement f h out one) (p : Preserves f s t)
    (c : h.Cursor m i k tail) : h.signatureAt t i = k :=
  c.read v.input (r.input v p)

#print axioms Preserves.refl
#print axioms Preserves.trans
#print axioms Preserves.outside
#print axioms Preserves.saved
#print axioms Stack.Good.buffer_region
#print axioms Preserves.child
#print axioms Preserves.parse
#print axioms Preserves.add
#print axioms Saved.outside
#print axioms Saved.input
#print axioms Saved.pool
#print axioms Saved.start
#print axioms Saved.read

end Crypto.BlsAggregate
