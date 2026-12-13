import Proofs.KzgShiftVals.ARMLoopState

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue encode_decodeValue encoded_canonical)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Cryptography.Bls (Fr)

theorem power_bound {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) :
    (readLimbs s.mem (localPower c.cpu).base).value < modulus :=
  loop.power.symm ▸ encoded_canonical (Fr.powNat (fieldFactor c) i)

theorem value_product {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (loop : LoopAt c s i) (more : i < c.n) :
    FrMul.referenceValue (readLimbs s.mem (scalarArea c i).base).value (readLimbs s.mem (localPower c.cpu).base).value =
      expectedResidue c i := by
  rw [loop.valuesLeft i (Nat.le_refl _) more, loop.power]
  have canonical : inputResidue c i < modulus := c.valuesCanonical i more
  have original := encode_decodeValue (inputResidue c i) canonical
  change FrMul.referenceValue (inputResidue c i) (encodeValue (Fr.powNat (fieldFactor c) i)) = _
  rw [← original]
  exact FrInverse.encode_mul _ _

theorem factor_value {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (loop : LoopAt c s i) :
    readLimbs s.mem (factorArea c.cpu).base = readLimbs c.cpu.mem (factorArea c.cpu).base :=
  loop.memory.read_scalar c.factorValid (by change 32 ≤ 32; decide) (factor_untouched c)

theorem off_value {base : Word} (c : Invocation base) {i j : Nat} (iWithin : i < c.n) (jWithin : j < c.n)
    (distinct : i ≠ j) : (scalarArea c i).Disjoint (scalarArea c j) := by
  rcases Nat.lt_or_gt_of_ne distinct with lesser | greater
  · exact values_separate c.valuesValid lesser jWithin
  · intro p h
    exact values_separate c.valuesValid greater iWithin p ⟨h.2, h.1⟩

end Crypto.Kzg.ShiftVals.ARM64
