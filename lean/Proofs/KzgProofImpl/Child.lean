import Proofs.KzgProofImpl.Preserved
import Proofs.KzgG1Lincomb.Protect

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch Outside)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned frame_base_end)

variable {f g : Stack} {r : Request} {p : Address} {a : Region}

structure Literal (r : Request) (f : Stack) (p : Address) : Prop where
  valid : (Region.mk p 8).Valid
  aligned : p.toNat % 8 = 0
  stack : (Region.mk p 8).Disjoint f.area
  work : (Region.mk p 8).Disjoint r.scratch
  dest : (Region.mk p 8).Disjoint r.out
  value : (Region.mk p 8).Disjoint r.value

theorem Literal.stable (h : Literal r f p) {m n : Arm64.Memory} (same : Unchanged r f m n) :
    n.read64 p = m.read64 p := by
  have eq := BatchInverse.load_same (m := n) (n := m) ⟨p,8⟩ h.valid 0 (by change 0+8 ≤ 8; decide)
    (fun q hp => same q (fun hit => h.stack q ⟨hp,hit⟩)
      (fun hit => hit.elim (fun x => h.work q ⟨hp,x⟩) (fun x => x.elim (fun y => h.dest q ⟨hp,y⟩) (fun y => h.value q ⟨hp,y⟩))))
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

theorem Layout.batchLayout (l : Layout r f) (count : Literal r f p) (child : Child f g) :
    BatchInverse.Layout (r.batch p) g := by
  refine ⟨⟨l.valid.batch ⟨p,8⟩ count.valid rfl count.work,child.good,?_,?_⟩,
    l.aligned.batch p count.aligned,child.stack⟩
  · intro q hit
    exact l.apart q (.inr (.inl (l.valid.inverses_inside q hit.1))) (l.child q (child.area.inside q hit.2))
  · intro q share inStack
    have hit := l.child q (child.area.inside q inStack)
    rcases share with x | x
    · exact l.apart q (.inr (.inl (l.valid.denom_inside q x))) hit
    · exact count.stack q ⟨x,hit⟩

theorem Layout.batchRead (l : Layout r f) (child : Child f g) {q : Address}
    (h : BatchInverse.available (r.batch p) g q) :
    available r f q ∨ (Region.mk p 8).Contains q := by
  rcases h with (x | x) | x | x
  · exact .inl (.inl (.inr (.inl (l.valid.denom_inside q x))))
  · exact .inr x
  · exact .inl (.inl (.inr (.inl (l.valid.inverses_inside q x))))
  · exact .inl (.inr (l.child q (child.area.inside q x)))

theorem Layout.batchWrite (l : Layout r f) (child : Child f g) {q : Address}
    (h : g.area.Contains q ∨ (r.batch p).dest.Contains q) :
    f.area.Contains q ∨ r.writable q := by
  rcases h with x | x
  · exact .inl (l.child q (child.area.inside q x))
  · exact .inr (.inl (l.valid.inverses_inside q x))

theorem Layout.batchEffect (l : Layout r f) (child : Child f g) {m n : Arm64.Memory}
    (h : BatchInverse.Unchanged (r.batch p) g m n) : Preserved r f m n := by
  refine Preserved.external (a := r.inverses) l ?_ (fun q x => .inl (l.valid.inverses_inside q x))
  exact fun q away => h q (mt (child.area.inside q) away)

end Crypto.Kzg.ProofImpl
