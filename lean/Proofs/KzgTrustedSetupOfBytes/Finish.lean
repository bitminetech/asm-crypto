import Proofs.KzgTrustedSetupOfBytes.Storage
import Proofs.KzgTrustedSetupOfBytes.Outcome
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1 Fp G2)
open Crypto.KzgBitReversal (Index reversed reversed_reversed)

/-- The three decoded arrays determine the exact setup. The Lagrange output
    uses the same destination-to-source permutation as EthLib. -/
def Settings (out : Address) (m : Arm64.Memory) (s : TrustedSetup) : Prop :=
  ∃ p : Points, s = p.setup ∧
    (∀ i : Index 12, BlsG1Double.readPoint m (out + BitVec.ofNat 64 (144*i.val)) =
      BlsG1Uncompress.encodePoint (p.lagrange (reversed 12 i))) ∧
    (∀ i : Fin 4096, BlsG1Double.readPoint m (out + BitVec.ofNat 64 (589824+144*i.val)) =
      BlsG1Uncompress.encodePoint (p.monomial i)) ∧
    (∀ i : Fin 65, BlsG2Double.readPoint m (out + BitVec.ofNat 64 (1179648+288*i.val)) =
      BlsG2Uncompress.encodePoint (p.second i))

theorem order (i : Index 12) :
    (reversed 12 i).val = EthLib.Cryptography.Kzg.BitReversal.reverseBits i.val 4096 :=
  Crypto.KzgBitReversal.reversed_eq_ethlib 12 i

variable {m : Arm64.Memory} {v : Input} {out : Address}

attribute [local irreducible] reference Points.setup pack block
set_option backward.isDefEq.respectTransparency true

theorem Prefix.complete (h : Prefix v out m 8257) (sized : Sized v) :
    ∃ s, reference v = .ok s ∧ Settings out m s := by
  have a (i : Index 12) := h (.lagrange i) (Position.bounds (.lagrange i)).1
  have b (i : Fin 4096) := h (.monomial i) (Position.bounds (.monomial i)).1
  have c (i : Fin 65) := h (.second i) (Position.bounds (.second i)).1
  simp only [Written] at a b c
  choose x hx using a
  choose y hy using b
  choose z hz using c
  let p : Points := ⟨x,y,z⟩
  have ok : Decoded v p := ⟨sized,fun i => (hx i).1,fun i => (hy i).1,fun i => (hz i).1⟩
  refine ⟨p.setup,ok.success,p,Eq.refl _,?_,?_,?_⟩
  · intro i
    have w := (hx (reversed 12 i)).2
    simp only [Position.slot,Crypto.HMACSHA256.regionSlice,settings,Position.offset,reversed_reversed] at w
    exact w
  · intro i
    exact (hy i).2
  · intro i
    exact (hz i).2

#print axioms order
#print axioms Prefix.complete

end Crypto.Kzg.TrustedSetupOfBytes
