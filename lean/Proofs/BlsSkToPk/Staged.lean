import Proofs.BlsSkToPk.Parsed

namespace Crypto.BlsSkToPk

open Crypto.Baseline (Region Address)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG1Double (readPoint pointValue coordinates decode)
open Crypto.BlsSecretKey (KeyBytes keyValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

theorem Literals.move {m n : Arm64.Memory} {xy one : Address} (lit : Literals m xy one)
    (v : (⟨xy,96⟩ : Region).Valid) (w : (⟨one,48⟩ : Region).Valid)
    (a : ∀ p, (⟨xy,96⟩ : Region).Contains p → n.cells p = m.cells p)
    (b : ∀ p, (⟨one,48⟩ : Region).Contains p → n.cells p = m.cells p) : Literals n xy one := by
  have x := read_field_agree (xy + 0#64) (slice_valid _ 0 48 v (by change _ ≤ 96; decide) (by decide))
    (fun p hit => a p (slice_inside _ 0 48 v (by change _ ≤ 96; decide) (by decide) p hit))
  have y := read_field_agree (xy + 48#64) (slice_valid _ 48 48 v (by change _ ≤ 96; decide) (by decide))
    (fun p hit => a p (slice_inside _ 48 48 v (by change _ ≤ 96; decide) (by decide) p hit))
  have z := read_field_agree one w b
  rw [BitVec.add_zero] at x
  exact ⟨by rw [fieldValue,x];exact lit.x,by rw [fieldValue,y];exact lit.y,by rw [fieldValue,z];exact lit.z⟩

structure Staged (f : Stack) (key : KeyBytes) (m n : Arm64.Memory) : Prop where
  point : pointValue n (f.low+32#64) = coordinates generator
  scalar : (readLimbs n f.low).value = keyValue key
  frame : ∀ p, ¬f.workspace.Contains p → n.cells p = m.cells p

theorem stage {f : Stack} {key : KeyBytes} {xy one : Address} {m n u : Arm64.Memory}
    (ok : accepted key = true) (parsed : Parsed key f m n) (c : Placement f.low xy one)
    (lit : Literals n xy one) (image : u = install n (f.low+32#64) xy one) :
    Staged f key m u := by
  rw [image]
  refine ⟨c.point n lit,by rw [c.scalar];exact parsed.value ok,?_⟩
  intro p away
  rw [Stack.workspace_eq] at away
  have a := c.frame n p (fun hit => away ((c.part 32 144 (by decide) (by decide)).2 p hit))
  apply a.trans
  apply parsed.frame
  rw [Stack.scalar_eq]
  have first := (c.part 0 32 (by decide) (by decide)).2
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at first
  exact fun hit => away (first p hit)

theorem Staged.arguments {f : Stack} {key : KeyBytes} {m n : Arm64.Memory} (h : Staged f key m n) :
    Crypto.BlsG1Neg.Valid (readPoint n (f.low+32#64)) ∧
    decode (readPoint n (f.low+32#64)) = generator ∧
    Crypto.BlsG1Double.onCurve (decode (readPoint n (f.low+32#64))) := by
  obtain ⟨valid,eq⟩ := BlsG1Mul.decoded_point h.point
  exact ⟨valid,eq,by rw [eq];exact .inr generator_curve⟩

theorem Parsed.literals {f : Stack} {key : KeyBytes} {m n u : Arm64.Memory} {xy one : Address}
    (h : Parsed key f m n) (good : f.Good) (lit : Literals u xy one)
    (before : ∀ p, ¬f.area.Contains p → m.cells p = u.cells p)
    (v : (⟨xy,96⟩ : Region).Valid) (w : (⟨one,48⟩ : Region).Valid)
    (a : f.area.Disjoint ⟨xy,96⟩) (b : f.area.Disjoint ⟨one,48⟩) : Literals n xy one := by
  have outside (p : Address) (away : ¬ f.area.Contains p) : n.cells p = u.cells p := by
    have fit : f.child + 32 ≤ f.bytes := by have := good.fits; unfold Stack.bytes; omega
    exact (h.frame p (fun hit => away (good.inside _ _ fit p hit))).trans (before p away)
  exact lit.move v w (fun p hit => outside p (fun x => a p ⟨x,hit⟩))
    (fun p hit => outside p (fun x => b p ⟨x,hit⟩))

end Crypto.BlsSkToPk
