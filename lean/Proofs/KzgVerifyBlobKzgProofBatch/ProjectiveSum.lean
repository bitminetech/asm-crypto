import Proofs.KzgVerifyBlobKzgProofBatch.ProjectiveBuckets
import Proofs.KzgVerifyBlobKzgProofBatch.NativeTerms
import Proofs.KzgVerifyImpl.Agreement

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Projective
open Crypto.Kzg.G1Fft (Matches)
open Crypto.Kzg.G1Lincomb (Buckets put byte placed sweep shift acc ready foldFirst_step
  shift_next acc_step acc_result windows)
open EthLib.Cryptography.Bls (Fr G1)

variable {n w i : Nat} {p q : Vector Point n} {a b : Buckets} {s t : Point}

open Weights (delta nativeTerms nativeSum)
open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography.Bls (pairFactor G2 pairingCheck)
open EthLib.Cryptography.Kzg (TrustedSetup)

theorem exact_acc (p : Vector Point n) (x : Vector Fr n) :
    combine p.toArray x.toArray = acc p x (windows x) (windows x) := by
  have one := combine_call (points := p.toArray) (weights := x.toArray) (by simp)
  have two := acc_result p x (size := 37160 + 32*p.toArray.size) (by
    rw [Vector.size_toArray]
    unfold G1Lincomb.required
    omega)
  rw [two] at one
  exact (Option.some.inj (Prod.mk.inj one).2).symm

theorem combine_matches {ps qs : Array Point} {xs : Array Fr} (lp : Array.size ps = n) (lq : Array.size qs = n)
    (lx : Array.size xs = n)
    (h : ∀ i (lt : i < n), Matches (ps[i]'(by omega)) (qs[i]'(by omega))) :
    Matches (combine ps xs) (combine qs xs) := by
  let p : Vector Point n := ⟨ps,lp⟩
  let q : Vector Point n := ⟨qs,lq⟩
  let x : Vector Fr n := ⟨xs,lx⟩
  have related : Related p q := h
  change Matches (combine p.toArray x.toArray) (combine q.toArray x.toArray)
  rw [exact_acc,exact_acc]
  exact accumulated related x _ le_rfl

variable {a : Batch}

def Valid (a : Batch) := ∀ i (lt : i < a.2.1.size), onCurve a.2.1[i]

theorem deltas (h : Valid a) (ok : Aligned n a) :
    Matches (nativeSum .differences a) (sum .differences a) := by
  obtain ⟨p,x⟩ := Weights.native_size .differences ok
  refine combine_matches p (terms_size .differences ok).1 x ?_
  intro j lt
  have hj := lt.trans_eq ok.2.1.symm
  have cg := h j hj
  have gen : onCurve G1.generator := .inr BlsSkToPk.generator_curve
  have same : Matches G1.generator G1.generator := ⟨gen,gen,rfl⟩
  have orig : Matches a.2.1[j] a.2.1[j] := ⟨cg,cg,rfl⟩
  simp only [nativeTerms,terms,Array.getElem_zipWith,delta]
  exact orig.add (same.mul _)

theorem factor (h : Matches s t) (q : G2) : pairFactor (s,q) = pairFactor (t,q) := by
  obtain ⟨inf,aff⟩ := VerifyImpl.projected h.projective
  simp only [pairFactor,inf,aff]

def nativeVerdict (setup : TrustedSetup) (a : Batch) :=
  pairingCheck #[(nativeSum .proofs a,G1.neg setup.g2Monomial[1]),
    (G1.add (nativeSum .differences a) (nativeSum .products a),G2.generator)]

theorem agree (setup : TrustedSetup) (ok : Aligned n a) (h : Valid a)
    (curve : onCurve (nativeSum .products a)) :
    nativeVerdict setup a = verdict setup a := by
  have prod : Matches (nativeSum .products a) (sum .products a) := ⟨curve,curve,rfl⟩
  have eq := factor ((deltas h ok).add prod) G2.generator
  change nativeVerdict setup a = pairingCheck #[(nativeSum .proofs a,G1.neg setup.g2Monomial[1]),
    (G1.add (sum .differences a) (sum .products a),G2.generator)]
  simp only [nativeVerdict,pairingCheck,List.filterMap_toArray,List.filterMap_cons,eq]

#print axioms exact_acc
#print axioms combine_matches
#print axioms deltas
#print axioms factor
#print axioms agree
end Crypto.Kzg.VerifyBlobKzgProofBatch.Projective
