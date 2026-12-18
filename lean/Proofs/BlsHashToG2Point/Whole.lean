import Proofs.BlsHashToG2Point.Footprint

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.HMACSHA256 (stackRegion regionSlice_inside regionSlices_disjoint)
open Crypto.Baseline (Address Region)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (canRead_write64 perm_write8)

variable {l : Layout} {sp top : Address} {d save : Nat} {i : Phase} {m n o : Arm64.Memory}

theorem Retained.store (m : Arm64.Memory) (p w : Address) : Retained m (m.write64 p w) :=
  ⟨by funext q; simp only [Arm64.Memory.write64,perm_write8],canRead_write64 m p w⟩

theorem Retained.header (m : Arm64.Memory) (l : Layout) : Retained m (l.initialized m) :=
  ((Retained.store _ _ _).trans (Retained.store _ _ _)).trans (Retained.store _ _ _)

theorem Footprint.header (v : l.Valid) (m : Arm64.Memory) :
    Footprint l top d m (l.initialized m) .field0 := by
  refine ⟨Retained.header _ _,?_⟩
  intro p work _ _
  have apart : (⟨p,1⟩ : Region).Disjoint l.work := by
    intro q both
    have b : p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 1 := both.1
    have eq : p = q := BitVec.eq_of_toNat_eq (by omega)
    exact work (eq.symm ▸ both.2)
  exact v.initialize_frame apart p (by change p.toNat ≤ p.toNat ∧ p.toNat < p.toNat + 1;omega)

theorem Footprint.compose (x : Footprint l top d m n .field0) (y : Footprint l top d n o i) :
    Footprint l top d m o i :=
  ⟨x.access.trans y.access,fun p w st ok =>
    (y.frame p w st ok).trans (x.frame p w st (by intro;contradiction))⟩

theorem Footprint.join (space : Room l sp (save+d)) (topEq : top = savedAt sp save)
    (x : Footprint l sp (save+d) m n .field0) (y : Footprint l top d n o i) :
    Footprint l sp (save+d) m o i := by
  subst top
  refine x.compose ⟨y.access,?_⟩
  exact fun p w st ok => y.frame p w (fun h => st (space.split_stack (Nat.le_refl _) p h)) ok

theorem Room.split_separation (space : Room l sp (save+d)) :
    (stackRegion sp save).Disjoint (stackRegion (savedAt sp save) d) := by
  change (⟨savedAt sp save,save⟩ : Region).Disjoint _
  rw [← XmdSpace.upper sp save d,← XmdSpace.lower]
  intro p h
  exact regionSlices_disjoint _ 0 d d save space.stack (by omega)
    (by change d+save ≤ save+d;omega) p ⟨h.2,h.1⟩

theorem Footprint.saved (space : Room l sp (save+d)) (topEq : top = savedAt sp save)
    (h : Footprint l top d m n i) : Same m n (stackRegion sp save) := by
  subst top
  exact fun p hit => h.outside p (space.no_buffer (space.sub (Nat.le_add_right _ _) hit))
    (fun k => space.split_separation p ⟨hit,k⟩)

theorem Footprint.after_header (space : Room l sp (save+d)) {top : Address}
    (topEq : top = savedAt sp save) (h : Footprint l top d (l.initialized m) n i) :
    Same m n (stackRegion sp save) :=
  (space.valid.initialize_frame (fun p hit => space.work p
    ⟨space.sub (Nat.le_add_right _ _) hit.1,hit.2⟩)).trans (h.saved space topEq)

theorem Footprint.no_commit (h : Footprint l sp d m n .failure)
    (space : Room l sp d) (separate : l.work.Disjoint (BlsG2Double.pointRegion l.point)) :
    Same m n (BlsG2Double.pointRegion l.point) := by
  intro p hit
  exact h.frame p (fun w => separate p ⟨w,hit⟩)
    (fun k => space.point p ⟨k,hit⟩) (by intro;contradiction)

#print axioms Retained.store
#print axioms Retained.header
#print axioms Footprint.header
#print axioms Footprint.compose
#print axioms Footprint.join
#print axioms Room.split_separation
#print axioms Footprint.saved
#print axioms Footprint.after_header
#print axioms Footprint.no_commit

end Crypto.BlsHashToG2Point
