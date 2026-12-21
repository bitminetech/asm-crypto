import Proofs.KzgRecoverCellsAndKzgProofs.Outcome
import EthLib.Cryptography.Proofs.Bls.Fr

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery

namespace Factor

def term (x a : Fr) (i : Nat) : Array Fr :=
  Array.replicate i Fr.zero ++ #[-x, Fr.one].map (· * a)

def advance (r : Array Fr) (x a : Fr) (i : Nat) :=
  addPolynomialcoeff r (term x a i)

theorem subtract (x a b : Fr) : -x * a + b = b - x * a := by
  apply toZMod_injective
  rw [toZMod_add,toZMod_sub,toZMod_mul,toZMod_mul,toZMod_neg,neg_mul,sub_eq_add_neg,add_comm]

theorem termSize (x a : Fr) (i : Nat) : (term x a i).size = i + 2 := by
  simp only [term,Array.size_append,Array.size_replicate,Array.size_map]
  rfl

theorem entry (x a : Fr) (i j : Nat) (h : j < (term x a i).size) :
    (term x a i)[j] = if j < i then Fr.zero else if j = i then -x * a else a := by
  have sz : j < i + 2 := h.trans_eq (termSize x a i)
  unfold term at h ⊢
  split
  · rw [Array.getElem_append_left (by simp;omega),Array.getElem_replicate]
  · rw [Array.getElem_append_right (by simp;omega),Array.getElem_map]
    split
    · simp only [show j - (Array.replicate i Fr.zero).size = 0 by simp;omega]
      rfl
    · simp only [show j - (Array.replicate i Fr.zero).size = 1 by simp;omega]
      exact Fr.one_mul a

theorem advanceSize {r : Array Fr} {i : Nat} (x a : Fr) (len : r.size = i + 1) :
    (advance r x a i).size = i + 2 := by
  rw [advance,addPolynomialcoeff,if_neg (by rw [termSize,len];omega)]
  exact (Array.size_ofFn ..).trans (termSize x a i)

theorem advanceAt {r : Array Fr} {i : Nat} (x a : Fr) (len : r.size = i + 1)
    (j : Nat) (h : j < (advance r x a i).size) :
    (advance r x a i)[j] =
      if hj : j < r.size then (if j < i then r[j] else r[j] - x * a) else a := by
  have cond : ¬ r.size ≥ (term x a i).size := by rw [termSize,len];omega
  have jb : j < (term x a i).size := by rw [termSize]; exact h.trans_eq (advanceSize x a len)
  simp only [advance,addPolynomialcoeff,if_neg cond,Array.getElem_ofFn]
  change (term x a i)[j] + (if h' : j < r.size then r[j] else Fr.zero) = _
  rw [entry]
  by_cases inside : j < r.size
  · simp only [dif_pos inside]
    by_cases small : j < i
    · simp only [if_pos small,Fr.zero_add]
    · simp only [if_neg small,if_pos (show j = i by omega),subtract]
  · simp only [dif_neg inside,if_neg (show ¬j < i by omega),if_neg (show j ≠ i by omega),Fr.add_zero]

#print axioms subtract
#print axioms termSize
#print axioms entry
#print axioms advanceSize
#print axioms advanceAt
end Factor
end Crypto.Kzg.RecoverCellsAndKzgProofs
