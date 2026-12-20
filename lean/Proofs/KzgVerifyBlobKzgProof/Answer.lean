import Proofs.KzgVerifyBlobKzgProof.Frame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged flip)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion disjoint_subsets)
open Crypto.Kzg.VerifyImpl (Slot)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open EthLib.Cryptography.Kzg (validateKzgG1Point Polynomial blobToPolynomial evaluatePolynomialInEvaluationForm)
variable {l : Layout} {v : Input} {k child : Stack} {m n u : Arm64.Memory}
  {a : Slot} {d : Nat} {c p : G1 Fp} {z y : Fr} {r : Address}

def Evaluated (v : Input) (y : Fr) : Prop :=
  ∃ poly : Polynomial, blobToPolynomial v.blob = .ok poly ∧
    evaluatePolynomialInEvaluationForm poly (challenge v) = .ok y

theorem Evaluated.unique {w : Fr} (h : Evaluated v y) (g : Evaluated v w) : y = w := by
  obtain ⟨a,pa,ha⟩ := h
  obtain ⟨b,pb,hb⟩ := g
  rw [pa] at pb
  cases pb
  rw [ha] at hb
  cases hb
  rfl

/-- The verdict is written only on success. On every error the old output survives. -/
structure Answer (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) (r : Address) : Prop where
  effect : Effect l v k m n
  returned : r = status v
  rollback : r ≠ 0 → Unchanged m n l.out
  success : r = 0 → ∃ b, reference v = .ok b ∧ n.read64 l.valid = if b then 1 else 0

theorem Trail.reject (h : Trail l v k m n) (eq : status v = r) (bad : r ≠ 0) :
    Answer l v k m n r :=
  ⟨h.toEffect,eq.symm,fun _ => h.valid,fun z => (bad z).elim⟩

theorem Trail.short (h : Trail l v k m n) (bad : v.capacity < required) :
    Answer l v k m n 1 := h.reject (VerifyBlobKzgProof.short v bad) (by decide)

theorem Trail.bad_commitment {e} (h : Trail l v k m n) (room : required ≤ v.capacity)
    (bad : validateKzgG1Point v.commitment = .error e) : Answer l v k m n 13 := by
  apply h.reject _ (by decide)
  rw [status,if_neg (Nat.not_lt.mpr room),invalid_commitment bad]
  rfl

theorem Trail.bad_blob {i} (h : Trail l v k m n) (room : required ≤ v.capacity)
    (hc : validateKzgG1Point v.commitment = .ok c)
    (bad : blobToPolynomial v.blob = .error (.invalidFieldElement i)) : Answer l v k m n 10 := by
  apply h.reject _ (by decide)
  rw [status,if_neg (Nat.not_lt.mpr room),invalid_blob hc bad]
  rfl

theorem Trail.bad_proof {e} (h : Trail l v k m n) (room : required ≤ v.capacity)
    (hc : validateKzgG1Point v.commitment = .ok c)
    (hy : Evaluated v y)
    (bad : validateKzgG1Point v.proof = .error e) : Answer l v k m n 14 := by
  apply h.reject _ (by decide)
  obtain ⟨poly,parsed,value⟩ := hy
  rw [status,if_neg (Nat.not_lt.mpr room),invalid_proof hc parsed rfl value bad]
  rfl

theorem Effect.accept (h : Effect l v k m n) (room : required ≤ v.capacity)
    (hc : validateKzgG1Point v.commitment = .ok c) (hz : challenge v = z)
    (hy : Evaluated v y) (hp : validateKzgG1Point v.proof = .ok p)
    (value : VerifyImpl.Result l.worker n (check v c z y p)) : Answer l v k m n 0 := by
  obtain ⟨poly,parsed,eval⟩ := hy
  subst z
  have eq := accepted hc parsed rfl eval hp
  refine ⟨h,?_,fun bad => (bad rfl).elim,fun _ => ⟨_,eq,value⟩⟩
  rw [status,if_neg (Nat.not_lt.mpr room),eq]
  rfl

theorem Answer.after (h : Answer l v k m n r) (valid : Valid l v)
    (tail : Trail l v k n u) : Answer l v k m u r := by
  refine ⟨h.effect.trans tail.toEffect,h.returned,fun bad => (h.rollback bad).trans tail.valid,?_⟩
  intro ok
  obtain ⟨b,eq,value⟩ := h.success ok
  exact ⟨b,eq,(BlsPairingCheck.keep_word tail.valid valid.out).trans value⟩

#print axioms Trail.reject
#print axioms Trail.short
#print axioms Trail.bad_commitment
#print axioms Trail.bad_blob
#print axioms Evaluated.unique
#print axioms Trail.bad_proof
#print axioms Effect.accept
#print axioms Answer.after

end Crypto.Kzg.VerifyBlobKzgProof
