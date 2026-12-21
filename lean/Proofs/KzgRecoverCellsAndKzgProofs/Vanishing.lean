import Proofs.KzgRecoverCellsAndKzgProofs.FactorProduct

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery

namespace Vanishing

open EthLib.Cryptography.Kzg (computeRootsOfUnity size_computeRootsOfUnity)
open EthLib.Cryptography.Kzg.BitReversal (reverseBits reverseBits_lt)
open EthLib.Cryptography.Kzg.Constants
open Crypto.Reference.KzgCellIndices

def short (xs : Array Fr) (n : Nat) := (xs.extract 0 n).foldl Factor.product #[Fr.one]

theorem start (xs : Array Fr) : short xs 0 = #[Fr.one] := by simp [short]

theorem push {xs : Array Fr} {i : Nat} (h : i < xs.size) :
    short xs (i+1) = Factor.product (short xs i) xs[i] := by
  rw [short,Array.extract_succ_right (by omega) h,Array.foldl_push]
  rfl

theorem length {xs : Array Fr} {n : Nat} (h : n ≤ xs.size) : (short xs n).size = n+1 := by
  induction n with
  | zero => rw [start]; rfl
  | succ n ih => rw [push h,Factor.productSize,ih (by omega)]

private theorem evaluate (xs : List Fr) (p : Array Fr) (h : p.size + xs.length ≤ 65) :
    xs.foldlM (fun acc x => multiplyPolynomialcoeff acc #[-x, Fr.one]) p =
      .ok (xs.foldl Factor.product p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [List.foldlM_cons,Factor.multiply p x (by omega),List.foldl_cons]
    exact ih _ (by rw [Factor.productSize];omega)

theorem shortResult (xs : Array Fr) (h : xs.size ≤ 64) :
    vanishingPolynomialcoeff xs = .ok (short xs xs.size) := by
  rw [vanishingPolynomialcoeff,short,Array.extract_size,← Array.foldlM_toList,← Array.foldl_toList]
  exact evaluate _ _ (by simp;omega)

def root (i : Nat) := (computeRootsOfUnity CELLS_PER_EXT_BLOB)[reverseBits i CELLS_PER_EXT_BLOB]'(by
  rw [size_computeRootsOfUnity]
  exact reverseBits_lt _ (by decide))

def expand (p : Array Fr) := Array.ofFn (n := FIELD_ELEMENTS_PER_EXT_BLOB) fun j =>
  if h : j.val % FIELD_ELEMENTS_PER_CELL = 0 ∧ j.val / FIELD_ELEMENTS_PER_CELL < p.size then
    p[j.val / FIELD_ELEMENTS_PER_CELL] else Fr.zero

def polynomial (ms : Array Nat) := expand (short (ms.map root) ms.size)

theorem vanishing (ms : Array Nat) (h : ms.size ≤ 64) :
    constructVanishingPolynomial ms = .ok (polynomial ms) := by
  have factor := shortResult (ms.map root) (by simpa using h)
  rw [Array.size_map] at factor
  rw [constructVanishingPolynomial,if_neg (by change ¬ms.size ≥ 128;omega)]
  change (vanishingPolynomialcoeff (ms.map root) >>= fun p => pure (expand p)) = _
  rw [factor]
  rfl

#print axioms start
#print axioms push
#print axioms length
#print axioms shortResult
#print axioms vanishing
end Vanishing
end Crypto.Kzg.RecoverCellsAndKzgProofs
