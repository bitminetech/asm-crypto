import Reference.KzgRootsOfUnity
import Proofs.KzgFrInverse.Scalar

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity

open Crypto.Kzg.FrInverse (encode)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers computePowersAux computeRootsOfUnity)
open EthLib.Cryptography.Kzg.Constants (BLS_MODULUS PRIMITIVE_ROOT_OF_UNITY)

theorem exponent_in_field (order : Nat) : exponent order < Fr.modulus := by
  calc exponent order ≤ Fr.modulus - 1 := Nat.div_le_self _ _
       _ < Fr.modulus := Nat.sub_lt (by decide +kernel) (by decide)

theorem exponent_fits (order : Nat) : exponent order < 2 ^ 256 :=
  (exponent_in_field order).trans (by decide +kernel)

theorem exponent_shift (k : Nat) : exponent (2 ^ k) = (Fr.modulus - 1) >>> k :=
  (Nat.shiftRight_eq_div_pow ..).symm

theorem upstream_root (order : Nat) :
    (Fr.ofNat PRIMITIVE_ROOT_OF_UNITY) ^ (Fr.ofNat (exponent order)) = root order := by
  change Fr.powNat generator (Fr.ofNat (exponent order)).val = Fr.powNat generator (exponent order)
  rw [Fr.val_ofNat, Nat.mod_eq_of_lt (exponent_in_field order)]

private theorem power_at (w current : Fr) (n i : Nat) (h : i < n) :
    (computePowersAux w current n)[i]'(by simp [h]) = current * Fr.powNat w i := by
  induction n generalizing current i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [computePowersAux, List.getElem_cons_zero, Fr.powNat_zero, Fr.mul_one]
    | succ i =>
      change (computePowersAux w (current * w) n)[i]'(by simp; omega) = _
      rw [ih (current * w) i (by omega), Fr.powNat_succ]
      rw [Fr.mul_assoc, Fr.mul_comm w (Fr.powNat w i)]

theorem upstream_roots (order : Nat) :
    computeRootsOfUnity order = computePowers (root order) order := by
  unfold computeRootsOfUnity
  change computePowers ((Fr.ofNat PRIMITIVE_ROOT_OF_UNITY) ^ Fr.ofNat (exponent order)) order = _
  rw [upstream_root]

theorem size_reference (order : Nat) : (reference order).size = order := by
  simp [reference]

private theorem array_power_at (w : Fr) (order : Nat) (i : Fin order) :
    (computePowers w order)[i.val]'(by simpa using i.isLt) = Fr.powNat w i.val := by
  change ((computePowersAux w Fr.one order).toArray)[i.val]'(by simpa using i.isLt) = _
  rw [List.getElem_toArray, power_at _ _ _ _ i.isLt, Fr.one_mul]

set_option maxHeartbeats 1000000 in
theorem reference_at (order : Nat) (i : Fin order) :
    (reference order)[i.val]'(by rw [size_reference]; exact i.isLt) =
      encode (Fr.powNat (root order) i.val) := by
  have arr : reference order = (computePowers (root order) order).map encode :=
    congrArg (·.map encode) (upstream_roots order)
  simp only [arr, Array.getElem_map, array_power_at]

theorem decode_encode (a : Fr) : FrInverse.decode (encode a) = a := by
  unfold FrInverse.decode encode
  rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt
    ((FrInverse.encoded_canonical a).trans (by decide +kernel)), FrInverse.decode_encodeValue]

theorem decode_reference_at (order : Nat) (i : Fin order) :
    FrInverse.decode ((reference order)[i.val]'(by rw [size_reference]; exact i.isLt)) =
      (computeRootsOfUnity order)[i.val]'(by simpa using i.isLt) := by
  rw [reference_at, decode_encode]
  simpa only [upstream_roots] using (array_power_at (root order) order i).symm

end Crypto.Kzg.RootsOfUnity
