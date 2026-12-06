import Proofs.BlsFp2Inverse.Arithmetic
import Proofs.BlsFp2Inverse.CallSites

namespace Crypto.BlsFp2Inverse

open Crypto.BlsFpNeg (modulus modulus_positive)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE toLE)

def scalarInverse (n : Nat) : Nat := fromFp (toFp n).inverse

def Site.destination : Site → Slot
  | .squareReal | .invertNorm => .temporary 0
  | .squareImag | .imagMagnitude => .temporary 48
  | .norm | .real => .output 0
  | .imag => .output 48

def Site.sources : Site → List Slot
  | .squareReal => [.input 0, .input 0]
  | .squareImag => [.input 48, .input 48]
  | .norm => [.temporary 0, .temporary 48]
  | .invertNorm => [.output 0]
  | .real => [.input 0, .temporary 0]
  | .imagMagnitude => [.input 48, .temporary 0]
  | .imag => [.temporary 48]

theorem arguments_match (site : Site) :
    site.arguments = (if site = .invertNorm then site.sources ++ [site.destination]
      else site.destination :: site.sources) := by cases site <;> rfl

theorem child_output_disjoint (site : Site) : site.destination ∉ site.sources := by
  cases site <;> decide

/-- The only words the wrapper can read before writing them are its two inputs. -/
def readsInitialized : List Slot → List Site → Bool
  | _, [] => true
  | ready, site :: rest =>
    site.sources.all (fun source => decide (source ∈ ready)) &&
      readsInitialized (site.destination :: ready) rest

theorem reads_initialized : readsInitialized [.input 0, .input 48] sites = true := by
  decide +kernel

structure ScalarOperators where
  mul : Nat → Nat → Nat
  add : Nat → Nat → Nat
  inverse : Nat → Nat
  negate : Nat → Nat

def fieldOperators : ScalarOperators :=
  ⟨referenceValue, fun x y => (x + y) % modulus, scalarInverse, fun x => (modulus - x) % modulus⟩

def Site.eval (site : Site) (scalar : ScalarOperators) (read : Slot → Nat) : Nat :=
  match site with
  | .squareReal => scalar.mul (read (.input 0)) (read (.input 0))
  | .squareImag => scalar.mul (read (.input 48)) (read (.input 48))
  | .norm => scalar.add (read (.temporary 0)) (read (.temporary 48))
  | .invertNorm => scalar.inverse (read (.output 0))
  | .real => scalar.mul (read (.input 0)) (read (.temporary 0))
  | .imagMagnitude => scalar.mul (read (.input 48)) (read (.temporary 0))
  | .imag => scalar.negate (read (.temporary 48))

abbrev Site.value (site : Site) := site.eval fieldOperators

structure ScalarOperators.Bounded (ops : ScalarOperators) (bound : Nat) : Prop where
  mul : ∀ x y, ops.mul x y < bound
  add : ∀ x y, ops.add x y < bound
  inverse : ∀ x, ops.inverse x < bound
  negate : ∀ x, ops.negate x < bound

private theorem eval_bound {ops : ScalarOperators} {bound : Nat}
    (h : ops.Bounded bound) (site : Site) (read : Slot → Nat) : site.eval ops read < bound := by
  cases site
  · exact h.mul _ _
  · exact h.mul _ _
  · exact h.add _ _
  · exact h.inverse _
  · exact h.mul _ _
  · exact h.mul _ _
  · exact h.negate _

private theorem field_bounded : fieldOperators.Bounded modulus :=
  ⟨Crypto.BlsFp2Mul.multiply_bound, fun x y => Nat.mod_lt (x + y) modulus_positive,
    fun x => (toFp x).inverse.lt, fun x => Nat.mod_lt (modulus - x) modulus_positive⟩

theorem value_canonical (site : Site) (read : Slot → Nat) : site.value read < modulus :=
  eval_bound field_bounded site read

def Site.step (site : Site) (scalar : ScalarOperators) (read : Slot → Nat) : Slot → Nat := fun slot =>
  if slot = site.destination then site.eval scalar read else read slot

abbrev Site.update (site : Site) := site.step fieldOperators

def runWith (scalar : ScalarOperators) (read : Slot → Nat) : Slot → Nat :=
  sites.foldl (fun values site => site.step scalar values) read

abbrev runValues := runWith fieldOperators

structure CallValues (site : Site) (before after : Slot → Nat) : Prop where
  value : after site.destination = site.value before
  others : ∀ slot, slot ≠ site.destination → after slot = before slot

theorem CallValues.result {site : Site} {before after : Slot → Nat} (run : CallValues site before after) :
    after = site.update before := by
  funext slot
  by_cases hit : slot = site.destination
  · simpa [Site.update, Site.step, hit] using run.value
  · simpa [Site.update, Site.step, hit] using run.others slot hit

private theorem run_with (scalar : ScalarOperators) (read : Slot → Nat) :
    let x := read (.input 0)
    let y := read (.input 48)
    let n := scalar.add (scalar.mul x x) (scalar.mul y y)
    let i := scalar.inverse n
    (runWith scalar read (.output 0), runWith scalar read (.output 48)) =
      (scalar.mul x i, scalar.negate (scalar.mul y i)) := by
  simp (config := { decide := true }) [runWith, sites, Site.step, Site.eval]

theorem run_values (read : Slot → Nat) :
    let x := read (.input 0)
    let y := read (.input 48)
    let n := (referenceValue x x + referenceValue y y) % modulus
    let i := scalarInverse n
    (runValues read (.output 0), runValues read (.output 48)) =
      (referenceValue x i, (modulus - referenceValue y i) % modulus) :=
  run_with fieldOperators read

set_option exponentiation.threshold 384 in
private theorem bytes_value (n : Nat) (bound : n < modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide))

theorem run_reference (input : Crypto.BlsFp2Add.Element) (read : Slot → Nat)
    (lo : read (.input 0) = ofLE input.c0) (hi : read (.input 48) = ofLE input.c1)
    (low : ofLE input.c0 < modulus) (high : ofLE input.c1 < modulus) :
    (runValues read (.output 0), runValues read (.output 48)) = reference input := by
  rw [run_values, lo, hi, ← kernel_eq_reference input low high]
  unfold kernel kernelNorm Crypto.BlsFpMul.referenceBytes Crypto.BlsFpAdd.reference
    Crypto.BlsFpNeg.reference Crypto.BlsFpInverse.reference
  simp only [bytes_value _ (Crypto.BlsFp2Mul.multiply_bound _ _), bytes_value _ (Nat.mod_lt _ modulus_positive)]
  let n := (referenceValue (ofLE input.c0) (ofLE input.c0) +
    referenceValue (ofLE input.c1) (ofLE input.c1)) % modulus
  have canonical : scalarInverse n < modulus := (toFp n).inverse.lt
  change (_, _) =
    (referenceValue _ (ofLE (toLE 48 (scalarInverse n))),
     (modulus - referenceValue _ (ofLE (toLE 48 (scalarInverse n)))) % modulus)
  rw [bytes_value _ canonical]

end Crypto.BlsFp2Inverse
