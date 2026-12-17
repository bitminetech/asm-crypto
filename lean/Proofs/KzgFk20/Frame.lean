import Proofs.KzgFk20.Phases
import Proofs.KzgG1Lincomb.Protect
import Proofs.KzgG1Fft.Protect
import Proofs.KzgBatchInverse.Unchanged
import Proofs.KzgG1Lincomb.Layout
import Proofs.KzgBatchInverse.Operands

set_option autoImplicit false
namespace Crypto.Kzg.Fk20
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Outside Scratch Stack slot flip_disjoint disjoint_part slot_aligned)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

def available (r : Request) (f : Stack) (p : Address) := r.live p ∨ f.area.Contains p

structure Layout (r : Request) (f : Stack) : Prop where
  valid : r.Valid
  aligned : r.Aligned
  good : G1Lincomb.FrameFit f
  stack : f.low.toNat % 16 = 0
  apart : ∀ p, r.live p → ¬f.area.Contains p

open Crypto.HMACSHA256 (stackRegion stackRegion_aligned frame_base_end)
open Crypto.Kzg.G1Fft (pointSlot)
variable {r : Request} {f g : Stack} {p : Address} {i e : Nat} {m n u : Arm64.Memory}
namespace Layout
theorem saved (h : Layout r f) : ∀ p, f.savedArea.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by have := h.good.fits;unfold Stack.bytes;omega)

theorem child (h : Layout r f) : ∀ p, f.callee.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by unfold Stack.bytes;omega)

end Layout

def Unchanged (r : Request) (f : Stack) (m n : Arm64.Memory) : Prop :=
  ∀ p, ¬f.area.Contains p → ¬r.writable p → n.cells p = m.cells p

structure Preserved (r : Request) (f : Stack) (m n : Arm64.Memory) : Prop where
  frame : Unchanged r f m n
  saved : ∀ p, f.savedArea.Contains p → n.cells p = m.cells p

theorem Preserved.trans (h : Preserved r f m n) (g : Preserved r f n u) : Preserved r f m u :=
  ⟨fun p x y => (g.frame p x y).trans (h.frame p x y),
    fun p x => (g.saved p x).trans (h.saved p x)⟩

theorem Preserved.same (e : n = m) : Preserved r f m n := by
  subst n
  exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Layout.callee_saved (h : Layout r f) : f.callee.Disjoint f.savedArea := by
  have fits := h.good.fits
  exact h.good.separate 0 f.child (f.bytes-f.saved) f.saved
    (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)

structure ReturnFrame (r : Request) (f : Stack) (m n : Arm64.Memory)
    (writes : Address → Prop) : Prop where
  outside : ∀ p, ¬f.callee.Contains p → ¬writes p → n.cells p = m.cells p

theorem ReturnFrame.keep {writes : Address → Prop} (h : ReturnFrame r f m n writes)
    (l : Layout r f) (sub : ∀ p, writes p → r.writable p) : Preserved r f m n :=
  ⟨fun p a b => h.outside p (mt (l.child p) a) (mt (sub p) b),
    fun p hp => h.outside p (fun x => l.callee_saved p ⟨x,hp⟩)
      (fun x => l.apart p (.inr (sub p x)) (l.saved p hp))⟩

theorem ReturnFrame.shared {writes : Address → Prop} (h : ReturnFrame r f m n writes)
    (l : Layout r f) (sub : ∀ p, writes p → r.writable p) : Fixed r m n :=
  fun p hp => (h.keep l sub).frame p (l.apart p (.inl hp)) (l.valid.fixed p hp)

theorem ReturnFrame.chain {read write : Address → Prop} (h : ReturnFrame r f m n read)
    (k : ReturnFrame r f n u write) (sub : ∀ p, read p → write p) : ReturnFrame r f m u write :=
  ⟨fun p a b => (k.outside p a b).trans (h.outside p a (mt (sub p) b))⟩

structure ChildFit (f g : Stack) : Prop where
  good : G1Lincomb.FrameFit g
  stack : g.low.toNat % 16 = 0
  area : Scratch f g.area

theorem Layout.fitStack (h : Layout r f) (offset : Nat)
    (top : g.top = f.low - BitVec.ofNat 64 offset)
    (size : g.bytes + offset ≤ f.child)
    (fits : g.saved ≤ g.caller)
    (aligned : (offset + g.caller) % 16 = 0) : ChildFit f g := by
  have room := h.good.low_room
  have enough := frame_base_end f.low offset (by omega)
  have ok : G1Lincomb.FrameFit g := ⟨by rw [top]; omega, fits⟩
  refine ⟨ok,?_,?_⟩
  · rw [Stack.low,top,BitVec.sub_sub,← BitVec.ofNat_add]
    exact stackRegion_aligned f.low (offset + g.caller) h.stack aligned
      (by unfold Stack.bytes at size;omega)
  · unfold Stack.area stackRegion
    rw [top,BitVec.sub_sub,← BitVec.ofNat_add,Nat.add_comm offset]
    exact h.good.slice (by omega) size


theorem Outside.frame {m n : Arm64.Memory} (h : BatchInverse.Outside f.callee m n) :
    ReturnFrame r f m n (fun _ => False) := ⟨fun q off _ => h q off⟩

structure Literal (r : Request) (f : Stack) (p : Address) : Prop where
  valid : (Region.mk p 8).Valid
  aligned : p.toNat % 8 = 0
  stack : (Region.mk p 8).Disjoint f.area
  work : (Region.mk p 8).Disjoint r.scratch
  dest : (Region.mk p 8).Disjoint r.out
  value : (Region.mk p 8).Disjoint r.output

theorem Literal.stable (h : Literal r f p) {m n : Arm64.Memory} (same : Unchanged r f m n) :
    n.read64 p = m.read64 p := by
  have eq := BatchInverse.load_same (m := n) (n := m) ⟨p,8⟩ h.valid 0 (by change 0+8 ≤ 8; decide)
    (fun q hp => same q (fun hit => h.stack q ⟨hp,hit⟩)
      (fun hit => hit.elim (fun x => h.work q ⟨hp,x⟩) (fun x => x.elim (fun y => h.value q ⟨hp,y⟩) (fun y => h.dest q ⟨hp,y⟩))))
  simpa using eq

structure Child (f g : Stack) : Prop where
  good : g.Good
  stack : g.low.toNat % 16 = 0
  area : Scratch f g.area

theorem Layout.childStack (h : Layout r f) (offset : Nat)
    (top : g.top = f.low - BitVec.ofNat 64 offset)
    (size : g.bytes + offset ≤ f.child)
    (fits : 64 + g.saved ≤ g.caller)
    (aligned : (offset + g.caller) % 16 = 0) : Child f g := by
  have room := h.good.low_room
  have enough := frame_base_end f.low offset (by omega)
  have ok : g.Good := ⟨by rw [top]; omega, fits⟩
  refine ⟨ok,?_,?_⟩
  · rw [Stack.low,top,BitVec.sub_sub,← BitVec.ofNat_add]
    exact stackRegion_aligned f.low (offset + g.caller) h.stack aligned
      (by unfold Stack.bytes at size;omega)
  · unfold Stack.area stackRegion
    rw [top,BitVec.sub_sub,← BitVec.ofNat_add,Nat.add_comm offset]
    exact h.good.slice (by omega) size


theorem Layout.linear_write (l : Layout r f) (he : e < 63)
    (h : (r.combination e).writable p) : r.scratch.Contains p :=
  h.elim (l.valid.arena_inside e p)
    (fun hp => l.valid.points_inside p (l.valid.point_inside (by omega : e < 128) p hp))

theorem Layout.linear_live (l : Layout r f) (he : e < 63)
    (h : (r.combination e).live p) : r.live p := by
  rcases h with (data|coeff|count)|w
  · exact .inl (.inl (l.valid.data_inside e p data))
  · exact .inl (.inr (l.valid.coeffs_inside he p coeff))
  · exact .inr (.inl (l.valid.length_inside p count))
  · exact .inr (.inl (l.linear_write he w))

theorem Layout.linear (l : Layout r f) (he : e < 63) (child : ChildFit f g) :
    G1Lincomb.Layout (r.combination e) g :=
  ⟨l.valid.linear he,l.aligned.linear e,child.good,child.stack,
    fun p hp hit => l.apart p (l.linear_live he hp) (l.child p (child.area.inside p hit))⟩

theorem Layout.fft (l : Layout r f) (count : Literal r f p) (child : Child f g)
    (fits : G1Fft.bias g + 320 + g.saved ≤ g.caller) : G1Fft.Layout (r.fft p) g := by
  have valid : (r.fft p).Valid := by
    refine ⟨by change 1 ≤ 7;decide,by change 2^7 * 144 < 2^64;decide,l.valid.points,l.valid.roots,count.valid,?_⟩
    rintro q (roots|size) write
    · exact l.valid.points_roots q ⟨write,roots⟩
    · exact count.work q ⟨size,l.valid.points_inside q write⟩
  refine ⟨valid,⟨l.aligned.points,count.aligned,l.aligned.roots⟩,child.good,child.stack,?_,fits⟩
  rintro q ((roots|size)|state) hit
  · exact l.apart q (.inr (.inl (l.valid.roots_inside q roots))) (l.child q (child.area.inside q hit))
  · exact count.stack q ⟨size,l.child q (child.area.inside q hit)⟩
  · exact l.apart q (.inr (.inl (l.valid.points_inside q state))) (l.child q (child.area.inside q hit))

#print axioms Layout.linear
#print axioms Layout.fft
end Crypto.Kzg.Fk20
