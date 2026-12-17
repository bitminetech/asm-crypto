import Proofs.KzgG1Lincomb.Transfer
import Proofs.KzgG1Lincomb.AddBuffers
import Proofs.KzgBatchInverse.Unchanged

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside scalar_same residue)
open Crypto.Kzg.FrInverse (encodeValue encode_decodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside caller_outside_delta)

structure Intact (r : Request) (f : Stack) (m t : Arm64.Memory) : Prop where
  outside : ∀ p, ¬f.area.Contains p → ¬r.writable p → t.cells p = m.cells p
  perm : ∀ p, t.perm p = m.perm p

structure Protected (r : Request) (f : Stack) (m t : Arm64.Memory) : Prop extends Intact r f m t where
  saved : ∀ p, f.savedArea.Contains p → t.cells p = m.cells p

variable {r : Request} {f : Stack} {c : Cursor} {m n t : Arm64.Memory} {i : Nat} {a : Region}

theorem Intact.refl (r : Request) (f : Stack) (m : Arm64.Memory) : Intact r f m m :=
  ⟨fun _ _ _ => rfl,fun _ => rfl⟩

theorem Intact.trans (h : Intact r f m n) (g : Intact r f n t) : Intact r f m t :=
  ⟨fun p a b => (g.outside p a b).trans (h.outside p a b),fun p => (g.perm p).trans (h.perm p)⟩

open Crypto.Kzg.G1Fft (same_point HasPoint Frame word_aligned wordRegion word_valid transferWord)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.BlsG1Double (readPoint)
open Crypto.Kzg.G1Fft (pointSlot)

theorem Intact.shared (h : Intact r f m t) (l : Layout r f) :
    ∀ p, r.shared p → t.cells p = m.cells p :=
  fun p hp => h.outside p (l.apart p (.inl hp)) (l.valid.fixed p hp)

theorem Intact.scalar (h : Intact r f m t) (l : Layout r f) (hi : i < r.n) :
    residue t (slot r.table i).base = residue m (slot r.table i).base :=
  scalar_same (l.scalar hi).valid rfl
    (fun p hp => h.shared l p (l.valid.scalar hi p hp))

theorem Intact.point (h : Intact r f m t) (l : Layout r f) (x : r.Inputs m) (i : Fin r.n) :
    HasPoint t (pointSlot r.data i.val) (r.src m)[i.val] :=
  (x.point i).move (same_point (l.input i.isLt).valid rfl
    (fun p hp => h.shared l p (l.valid.point i.isLt p hp)))

theorem Protected.same (eq : t = m) : Protected r f m t := by
  subst t
  exact ⟨Intact.refl _ _ _, fun _ _ => rfl⟩

theorem Protected.stack (out : Outside f.area m t)
    (perm : ∀ p, t.perm p = m.perm p)
    (save : ∀ p, f.savedArea.Contains p → t.cells p = m.cells p) : Protected r f m t :=
  ⟨⟨fun p hp _ => out p hp,perm⟩,save⟩

theorem Protected.child (l : Enough r f) {op : Site} (hc : c.Valid r.n op)
    (frame : Frame f (op.dest r f c) m t) (perm : ∀ p, t.perm p = m.perm p) :
    Protected r f m t := by
  have z := (l.blocks hc).z
  refine ⟨⟨fun p hp hq => frame p (mt (l.child p) hp) (fun hit =>
    (z.writable p hit).elim hq hp),perm⟩,?_⟩
  have split : f.callee.Disjoint f.savedArea :=
    l.good.separate _ _ _ _ (by have := l.good.fits;unfold Stack.bytes;omega) (by have := l.good.fits;unfold Stack.bytes;omega)
  exact fun p hp => frame p (fun a => split p ⟨a,hp⟩) (fun a => z.saved p ⟨a,hp⟩)

theorem Protected.copy (l : Layout r f) {b : Region} (z : Dest r f b 144) (hi : i < 18)
    (eq : t = transferWord a b m i) (perm : ∀ p, t.perm p = m.perm p) : Protected r f m t := by
  subst t
  obtain ⟨v,inside⟩ := word_valid z.valid z.width hi
  have out : Outside (wordRegion b i) m (transferWord a b m i) :=
    fun p hp => write64_cells_outside _ _ _ _ (caller_outside_delta _ v p hp)
  exact ⟨⟨fun p hs hp => out p (fun hit => (z.writable p (inside p hit)).elim hp hs),
    perm⟩,fun p hp => out p (fun hit => z.saved p ⟨inside p hit,hp⟩)⟩

structure Immutable (r : Request) (f : Stack) (a : Region) : Prop where
  valid : a.Valid
  away : f.area.Disjoint a
  frozen : ∀ p, a.Contains p → ¬r.writable p

theorem FrameFit.low_room (h : FrameFit f) : f.child ≤ f.low.toNat := by
  have room := h.room
  unfold Stack.bytes at room
  have lim := f.top.isLt
  rw [Stack.low,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_valid)
open Crypto.Kzg.BatchInverse (Scratch)
theorem FrameFit.slice (g : FrameFit f) {below size : Nat} (l : size ≤ below) (hi : below ≤ f.child) :
    Scratch f ⟨f.low - BitVec.ofNat 64 below,size⟩ := by
  have valid := stackRegion_valid _ _ g.low_room
  have eq : regionSlice (stackRegion f.low f.child) (f.child-below) size =
      ⟨f.low - BitVec.ofNat 64 below,size⟩ := by
    rw [stackRegion_slice _ _ _ _ (by omega),show f.child - (f.child-below) = below by omega]
  rw [← eq]
  refine ⟨regionSlice_valid _ _ _ valid (by change _ ≤ f.child; omega),?_⟩
  rw [Stack.callee_eq]
  exact regionSlice_inside _ _ _ valid (by change _ ≤ f.child; omega)

theorem FrameFit.split (g : FrameFit f) {n : Nat} (h : n+8 ≤ f.child) :
    (stackRegion (f.low - 8#64) n).Disjoint ⟨f.low - 8#64,8⟩ := by
  have v := stackRegion_valid _ _ g.low_room
  have d := regionSlices_disjoint _ (f.child-(n+8)) n (f.child-8) 8 v (by omega) (by change _ ≤ f.child; omega)
  rw [stackRegion_slice _ _ _ _ (by omega),stackRegion_slice _ _ _ _ (by omega),
    show f.child-(f.child-(n+8)) = n+8 by omega,show f.child-(f.child-8) = 8 by omega,
    Nat.add_comm n 8,BitVec.ofNat_add] at d
  unfold stackRegion
  rw [BitVec.sub_sub]
  exact d

theorem FrameFit.link (g : FrameFit f) (h : 8 ≤ f.child) : Scratch f ⟨f.low - 8#64,8⟩ :=
  slice g (Nat.le_refl 8) h

theorem FrameFit.below (g : FrameFit f) {n : Nat} (h : n+8 ≤ f.child) :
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


#print axioms Protected.child
#print axioms Protected.copy
end Crypto.Kzg.G1Lincomb
