import Proofs.KzgBatchInverse.Operands

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_valid)
variable {f : Stack} {r : Request} {a b d : Region}

structure Scratch (f : Stack) (a : Region) : Prop where
  valid : a.Valid
  inside : ∀ p, a.Contains p → f.callee.Contains p

theorem Scratch.area (s : Scratch f a) (h : f.Good) (p : Address) (hp : a.Contains p) :
    f.area.Contains p := h.isolated.1 p (s.inside p hp)

theorem Scratch.away (s : Scratch f a) (b' : Block r f b) : a.Disjoint b :=
  disjoint_part b'.away s.inside

theorem Scratch.slice (g : f.Good) {below size : Nat} (l : size ≤ below) (hi : below ≤ f.child) :
    Scratch f ⟨f.low - BitVec.ofNat 64 below,size⟩ := by
  have valid := stackRegion_valid _ _ g.low_room
  have eq : regionSlice (stackRegion f.low f.child) (f.child-below) size =
      ⟨f.low - BitVec.ofNat 64 below,size⟩ := by
    rw [stackRegion_slice _ _ _ _ (by omega),show f.child - (f.child-below) = below by omega]
  rw [← eq]
  refine ⟨regionSlice_valid _ _ _ valid (by change _ ≤ f.child; omega),?_⟩
  rw [Stack.callee_eq]
  exact regionSlice_inside _ _ _ valid (by change _ ≤ f.child; omega)

theorem Scratch.split (g : f.Good) {n : Nat} (h : n+8 ≤ f.child) :
    (stackRegion (f.low - 8#64) n).Disjoint ⟨f.low - 8#64,8⟩ := by
  have v := stackRegion_valid _ _ g.low_room
  have d := regionSlices_disjoint _ (f.child-(n+8)) n (f.child-8) 8 v (by omega) (by change _ ≤ f.child; omega)
  rw [stackRegion_slice _ _ _ _ (by omega),stackRegion_slice _ _ _ _ (by omega),
    show f.child-(f.child-(n+8)) = n+8 by omega,show f.child-(f.child-8) = 8 by omega,
    Nat.add_comm n 8,BitVec.ofNat_add] at d
  unfold stackRegion
  rw [BitVec.sub_sub]
  exact d

theorem Scratch.link (g : f.Good) (h : 8 ≤ f.child) : Scratch f ⟨f.low - 8#64,8⟩ :=
  slice g (Nat.le_refl 8) h

theorem Scratch.below (g : f.Good) {n : Nat} (h : n+8 ≤ f.child) :
    Scratch f (stackRegion (f.low - 8#64) n) := by
  unfold stackRegion
  rw [BitVec.sub_sub,← BitVec.ofNat_add]
  exact slice g (by omega) (by omega)

theorem Layout.link_aligned (l : Layout r f) : (f.low - 8#64).toNat % 16 = 8 := by
  have h := l.stack
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem Layout.link_room (l : Layout r f) {n : Nat} (h : n+8 ≤ f.child) :
    n ≤ (f.low - 8#64).toNat := by
  have room := l.good.low_room
  have := f.low.isLt
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

end Crypto.Kzg.BatchInverse
