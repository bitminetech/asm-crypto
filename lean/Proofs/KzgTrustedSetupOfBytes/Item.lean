import Proofs.KzgTrustedSetupOfBytes.Series

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.BlsHashToG2Point (Retained)

variable {v : Input} {l : Layout v} {c : Series} {k : Stack}
variable {m n t : Arm64.Memory} {i : Fin c.count}

theorem aligned_shift (a : Address) (d : Nat) (p : a.toNat % 8 = 0) (q : d % 8 = 0) :
    (a + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Series.input_aligned (c : Series) (l : Layout v) (i : Fin c.count) :
    (c.input l i).base.toNat % 8 = 0 := by
  apply aligned_shift _ _ (c.source l).aligned
  have a : (c.source l).offset % 8 = 0 := (c.source l).layout.2.1
  have b : c.width % 8 = 0 := by cases c <;> decide
  rw [Nat.add_mod,Nat.mul_mod,a,b]
  simp

theorem Position.aligned {out : Address} (p : Position) (h : out.toNat % 8 = 0) :
    (p.slot out).base.toNat % 8 = 0 := by
  apply aligned_shift _ _ h
  cases p <;> simp only [Position.offset] <;> omega

theorem Series.output_valid (c : Series) (h : Valid l) (i : Fin c.count) :
    (c.output l i).Valid := (c.position i).valid h.valid

theorem Series.output_aligned (c : Series) (h : Valid l) (i : Fin c.count) :
    (c.output l i).base.toNat % 8 = 0 := (c.position i).aligned h.aligned

theorem Series.input_inside (c : Series) (l : Layout v) (sz : Sized v) (i : Fin c.count) :
    Within (c.input l i) (c.source l).area :=
  (c.source l).inside (c.lengths sz) i

theorem Series.output_inside (c : Series) (h : Valid l) (i : Fin c.count) :
    Within (c.output l i) (settings l.out) :=
  (c.position i).inside h.valid

theorem Space.source (room : Space l k) (c : Series) :
    k.full.Disjoint (c.source l).area := by
  cases c
  · exact room.lagrange
  · exact room.monomial
  · exact room.second

theorem Space.separate (room : Space l k) (sz : Sized v) (i : Fin c.count) :
    (c.input l i).Disjoint (c.output l i) := by
  have h : (c.source l).area.Disjoint (settings l.out) := by
    cases c
    · exact room.valid.lagrange
    · exact room.valid.monomial
    · exact room.valid.second
  exact fun x hit => h x ⟨c.input_inside l sz i x hit.1,c.output_inside room.valid i x hit.2⟩

theorem Space.child_output (room : Space l k) (i : Fin c.count) {depth : Nat} (fit : depth ≤ k.depth) :
    (stackRegion k.child depth).Disjoint (c.output l i) :=
  fun x hit => room.out x ⟨Stack.child_in room.room fit x hit.1,c.output_inside room.valid i x hit.2⟩

theorem Space.child_input (room : Space l k) (sz : Sized v) (i : Fin c.count)
    {depth : Nat} (fit : depth ≤ k.depth) :
    (stackRegion k.child depth).Disjoint (c.input l i) :=
  fun x hit => room.source c x ⟨Stack.child_in room.room fit x hit.1,c.input_inside l sz i x hit.2⟩

/-- Only the child stack, the call's link slot and this point may have changed. -/
structure ItemEffect (l : Layout v) (k : Stack) (i : Fin c.count) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  saved : Unchanged m n k.localFrame
  outside : ∀ x, ¬k.full.Contains x → ¬(c.output l i).Contains x → n.cells x = m.cells x

theorem ItemEffect.effect (h : ItemEffect (c := c) l k i m n) (valid : Valid l) :
    Effect l.out k m n :=
  ⟨h.access,fun x away z => h.outside x away (fun hit => z (c.output_inside valid i x hit))⟩

theorem ItemEffect.advance (h : ItemEffect (c := c) l k i m n) (room : Space l k)
    (prior : Prefix v l.out m (c.prior + i.val)) (written : Written v l.out n (c.position i)) :
    Prefix v l.out n (c.prior + i.val+1) := by
  rw [← c.rank i] at prior ⊢
  exact prior.advance written room.valid.valid
    (fun x yes no => h.outside x (fun hit => room.out x ⟨hit,yes⟩) no)

#print axioms aligned_shift
#print axioms Series.input_aligned
#print axioms Position.aligned
#print axioms Series.output_valid
#print axioms Series.output_aligned
#print axioms Series.input_inside
#print axioms Series.output_inside
#print axioms Space.source
#print axioms Space.separate
#print axioms Space.child_output
#print axioms Space.child_input
#print axioms ItemEffect.effect
#print axioms ItemEffect.advance

end Crypto.Kzg.TrustedSetupOfBytes
