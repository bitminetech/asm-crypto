import Proofs.KzgTrustedSetupOfBytes.Parsed

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.HMACSHA256 (stackRegion)

variable {v : Input} {l : Layout v} {c : Series} {i : Fin c.count}
variable {k : Stack} {m n t : Arm64.Memory} {width depth : Nat} {r : Address}

theorem Series.input_region (w : c.width = width) {x : Address} (arg : x = (c.input l i).base) :
    (⟨x,width⟩ : Region) = c.input l i := by
  rw [arg,← w]
  rfl

theorem Series.output_region (w : c.width = width) {x : Address} (arg : x = (c.output l i).base) :
    (⟨x,3*width⟩ : Region) = c.output l i := by
  rw [arg,← w]
  cases c <;> rfl

theorem Series.encoded (w : c.width = width) (h : Contents l m) (sz : Sized v)
    {x : Address} (arg : x = (c.input l i).base) :
    (Vector.ofFn fun j : Fin width => UInt8.ofBitVec (m.read8 (x + BitVec.ofNat 64 j.val))) =
      block width (c.data v) i.val := by
  subst width x
  ext j hj
  rw [Vector.getElem_ofFn,c.input_bytes h sz i ⟨j,hj⟩]

theorem Parsed.first (w : c.width = 48)
    (code : r = BlsG1Uncompress.status (block 48 (c.data v) i.val))
    (point : ∀ p, BlsG1Uncompress.reference (block 48 (c.data v) i.val) = some p →
      BlsG1Double.readPoint m (c.output l i).base = p) :
    Parsed v l.out m (c.position i) r := by
  cases c
  · exact Parsed.lagrange (l := l) (i := i) code point
  · exact Parsed.monomial (l := l) (i := i) code point
  · contradiction

theorem Parsed.last (w : c.width = 96)
    (code : r = BlsG2Uncompress.status (block 96 (c.data v) i.val))
    (point : ∀ p, BlsG2Uncompress.reference (block 96 (c.data v) i.val) = some p →
      BlsG2Double.readPoint m (c.output l i).base = p) :
    Parsed v l.out m (c.position i) r := by
  cases c
  · contradiction
  · contradiction
  · exact Parsed.second (l := l) (i := i) code point

theorem Space.item_effect (h : Space l k) (i : Fin c.count) (fit : depth ≤ k.depth)
    (perm : Retained m n)
    (cells : ∀ x, ¬(stackRegion k.child depth).Contains x →
      ¬(c.output l i).Contains x → n.cells x = m.cells x) :
    ItemEffect (c := c) l k i m n := by
  refine ⟨perm,?_,fun x no => cells x (fun hit => no (Stack.child_in h.room fit x hit))⟩
  intro x localHit
  exact cells x (fun hit => Stack.child_local h.room fit x ⟨hit,localHit⟩)
    (fun hit => h.out x ⟨Stack.local_in h.room x localHit,c.output_inside h.valid i x hit⟩)

theorem ItemEffect.prepend_link (h : ItemEffect (c := c) l k i n t) (fit : k.fits)
    (perm : Retained m n) (cells : ∀ x, ¬k.returnSlot.Contains x → n.cells x = m.cells x) :
    ItemEffect (c := c) l k i m t :=
  ⟨perm.trans h.access,fun x hit => (h.saved x hit).trans
    (cells x (fun p => Stack.link_local fit x ⟨p,hit⟩)),
    fun x away z => (h.outside x away z).trans (cells x (fun p => away (Stack.link_in fit x p)))⟩

#print axioms Series.input_region
#print axioms Series.output_region
#print axioms Series.encoded
#print axioms Parsed.first
#print axioms Parsed.last
#print axioms Space.item_effect
#print axioms ItemEffect.prepend_link

end Crypto.Kzg.TrustedSetupOfBytes
