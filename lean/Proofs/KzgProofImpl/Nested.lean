import Proofs.KzgProofImpl.Complete
import Proofs.KzgProofImpl.Frozen
import Proofs.KzgEvaluate.Layout
import Proofs.KzgQuotientInDomain.Layout

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch slot residue words words_same)
open Crypto.Kzg.QuotientInDomain (Holds)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f g : Stack} {m n k u : Arm64.Memory} {p : Address} {i : Nat}

theorem Layout.hit_writable (h : Layout r f) (hi : i < 4096) (hw : (r.hit i).writable p) :
    r.writable p := by
  rcases hw with x|x
  · exact .inl (h.valid.space_inside p x)
  · exact .inl (h.valid.quotient_inside p (slot_part hi h.valid.quotient rfl p x))

theorem Layout.hit_live (h : Layout r f) (hi : i < 4096) (hp : (r.hit i).live p) :
    r.live p := by
  rcases hp with (x|x|x)|x
  · exact .inr (.inl (h.valid.roots_inside p (slot_part hi h.valid.roots rfl p x)))
  · exact .inl (.inr (.inr x))
  · exact .inr (.inr (.inr x))
  · exact .inr (h.hit_writable hi x)

theorem Layout.eval_writable (h : Layout r f) (hw : r.eval.writable p) : r.writable p :=
  hw.elim (fun x => .inl (h.valid.space_inside p x)) (fun x => .inr (.inr x))

theorem Layout.eval_live (h : Layout r f) (hp : r.eval.live p) : r.live p :=
  hp.elim (fun x => .inl (.inr x)) (fun x => .inr (h.eval_writable x))

theorem Layout.linear_writable (h : Layout r f) (hw : r.combination.writable p) : r.writable p :=
  hw.elim (fun x => .inl (h.valid.arena_inside p x)) (fun x => .inr (.inl x))

theorem Layout.linear_live (h : Layout r f) (hp : r.combination.live p) : r.live p := by
  rcases hp with (x|x|x)|x
  · exact .inl (.inl (h.valid.lagrange_inside p x))
  · exact .inr (.inl (h.valid.quotient_inside p x))
  · exact .inr (.inl (h.valid.length_inside p x))
  · exact .inr (h.linear_writable x)

theorem Layout.hit_layout (h : Layout r f) (hi : i < 4096)
    (child : Child f g) (off : (g.caller-g.saved) % 8 = 0) :
    QuotientInDomain.Layout (r.hit i) g :=
  ⟨h.valid.hit hi,h.aligned.hit i,child.good,child.stack,fun q hq x =>
    h.apart q (h.hit_live hi hq) (h.child q (child.area.inside q x)),off⟩

theorem Layout.eval_layout (h : Layout r f) (child : Child f g) (off : (g.caller-g.saved) % 8 = 0) :
    Evaluate.Layout r.eval g :=
  ⟨h.valid.eval,h.aligned.eval,child.good,child.stack,fun q hq x =>
    h.apart q (h.eval_live hq) (h.child q (child.area.inside q x)),off⟩

theorem Layout.linear_layout (h : Layout r f) (low : g.low.toNat % 16 = 0)
    (fit : G1Lincomb.FrameFit g) (child : Scratch f g.area) :
    G1Lincomb.Layout r.combination g :=
  ⟨h.valid.linear,h.aligned.linear,fit,low,fun q hq x =>
    h.apart q (h.linear_live hq) (h.child q (child.inside q x))⟩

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

theorem ReturnFrame.hit {x : Fr} (h : ReturnFrame r f m n (r.hit i).writable)
    (l : Layout r f) (v : residue n (r.hit i).result = encodeValue x) :
    Store r (slot r.quotient i) m n x :=
  ⟨v,fun p hp a b => h.outside p (mt (l.child p) (l.apart p hp)) (fun z => z.elim a b)⟩

#print axioms Layout.linear_layout
#print axioms ReturnFrame.hit

end Crypto.Kzg.ProofImpl
