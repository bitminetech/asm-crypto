import Proofs.KzgG1Fft.Group
import Proofs.KzgFft.Order

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
namespace Crypto.Kzg.G1Fft
open Crypto.Kzg.Fft (low high low_coords high_coords ordinal ordinal_low ordinal_high ordinal_lt low_lt high_lt other)
open Crypto.KzgBitReversal (Index reversed)
open EthLib.Cryptography.Bls (G1 Fr)

variable (src : Nat → Point) (roots : Nat → Fr)

def slot (m j i : Nat) : Point :=
  (block src roots m j (i / 2^j))[i % 2^j]'(Nat.mod_lt _ (Nat.two_pow_pos _))

theorem first_slot (k : Nat) (i : Index k) : slot src roots k 0 i = src (reversed k i).val := by
  simpa only [slot,Nat.pow_zero,Nat.div_one,Nat.mod_one] using initial src roots k i

theorem last_slot {k : Nat} (i : Index k) : slot src roots 0 k i = (block src roots 0 k 0)[i] := by
  simp [slot,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]

variable (m j t : Nat)

private theorem low_block (h t : Nat) (hh : 0 < h) :
    low h t / h = 2 * (t / h) ∧ low h t % h = t % h := by
  rw [low, Nat.mul_comm 2, Nat.mul_assoc,Nat.add_comm,Nat.add_mul_div_left _ _ hh,
    Nat.div_eq_of_lt (Nat.mod_lt _ hh),Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_mod]
  exact ⟨rfl,rfl⟩

private theorem high_block (h t : Nat) (hh : 0 < h) :
    high h t / h = 2 * (t / h) + 1 ∧ high h t % h = t % h := by
  obtain ⟨a,b⟩ := low_block h t hh
  rw [high,Nat.add_div_right _ hh,Nat.add_mod_right,a,b]
  exact ⟨rfl,rfl⟩

theorem butterfly :
    let l := slot src roots (m+1) j (low (2^j) t)
    let r := slot src roots (m+1) j (high (2^j) t)
    let p := G1.mul r (roots (2^m * (t % 2^j)))
    slot src roots m (j+1) (low (2^j) t) = G1.add l p ∧
    slot src roots m (j+1) (high (2^j) t) = G1.add l p.neg := by
  have hh := Nat.two_pow_pos j
  obtain ⟨a,b⟩ := low_block _ t hh
  obtain ⟨c,d⟩ := high_block _ t hh
  obtain ⟨e,f⟩ := low_coords hh t
  obtain ⟨g,h⟩ := high_coords hh t
  have eq : 2^(j+1) = 2 * 2^j := by rw [Nat.pow_succ,Nat.mul_comm]
  dsimp only
  let i : Index j := ⟨t % 2^j,Nat.mod_lt _ hh⟩
  have q : low (2^j) t / 2^(j+1) = t / 2^j := by rw [eq,e]
  have q' : high (2^j) t / 2^(j+1) = t / 2^j := by rw [eq,g]
  have l : low (2^j) t % 2^(j+1) = t % 2^j := by rw [eq,f]
  have r : high (2^j) t % 2^(j+1) = 2^j + t % 2^j := by rw [eq,h,Nat.add_comm]
  simp only [slot,q,q',l,r,a,b,c,d]
  exact ⟨left src roots m j (t / 2^j) i,right src roots m j (t / 2^j) i⟩

/-- Pairs below t have already advanced one level in the recursion. -/
def Partial (n m j t : Nat) (a : Nat → Point) :=
  ∀ i, i < n → Matches (a i)
    (if ordinal (2^j) i < t then slot src roots m (j+1) i else slot src roots (m+1) j i)

def Layer (n m j : Nat) (a : Nat → Point) :=
  ∀ i, i < n → Matches (a i) (slot src roots m j i)

structure Updated (n h t : Nat) (a b : Nat → Point) (r : Fr) : Prop where
  sum : b (low h t) = (a (low h t)).add (Crypto.BlsG1Mul.reference r.val (a (high h t)))
  difference : b (high h t) = (a (low h t)).add (Crypto.BlsG1Mul.reference r.val (a (high h t))).neg
  untouched : ∀ i, i < n → i ≠ low h t → i ≠ high h t → b i = a i

variable {src roots m j t} {n : Nat} {a b : Nat → Point}

theorem Layer.start (r : Layer src roots n (m+1) j a) : Partial src roots n m j 0 a := by
  intro i hi
  rw [if_neg (Nat.not_lt_zero _)]
  exact r i hi

theorem Partial.advance (p : Partial src roots n m j t a)
    (size : n = 2^m * (2 * 2^j)) (ok : t < 2^m * 2^j)
    (step : Updated n (2^j) t a b (roots (2^m * (t % 2^j)))) :
    Partial src roots n m j (t+1) b := by
  have hh := Nat.two_pow_pos j
  have u := p _ (low_lt size ok)
  have v := p _ (high_lt size ok)
  rw [ordinal_low hh,if_neg (Nat.lt_irrefl _)] at u
  rw [ordinal_high hh,if_neg (Nat.lt_irrefl _)] at v
  have product := v.mul (roots (2^m * (t % 2^j)))
  obtain ⟨plus,minus⟩ := butterfly src roots m j t
  intro i hi
  by_cases l : i = low (2^j) t
  · subst i
    rw [ordinal_low hh,if_pos (Nat.lt_succ_self _),plus,step.sum]
    exact u.add product
  by_cases r : i = high (2^j) t
  · subst i
    rw [ordinal_high hh,if_pos (Nat.lt_succ_self _),minus,step.difference]
    exact u.add product.neg
  have ne := other hh l r
  have same : ordinal (2^j) i < t+1 ↔ ordinal (2^j) i < t := by omega
  rw [step.untouched i hi l r,if_congr same rfl rfl]
  exact p i hi

theorem Partial.finish (p : Partial src roots n m j (2^m * 2^j) a)
    (size : n = 2^m * (2 * 2^j)) : Layer src roots n m (j+1) a := by
  intro i hi
  have match' := p i hi
  rw [if_pos (ordinal_lt size hi)] at match'
  exact match'

#print axioms Partial.advance
end Crypto.Kzg.G1Fft
