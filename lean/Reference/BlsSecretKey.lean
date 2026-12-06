import EthLib.Cryptography.Bls.Signatures
import EthLib.Cryptography.Proofs.Bls.Fr
import EthLib.Base.Proofs.Bytes

namespace Crypto.BlsSecretKey

open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (ofBE toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (BlsError Fr)
open EthLib.Cryptography.Bls.Signatures (SecretKey)

abbrev KeyBytes := Vector UInt8 32

def keyValue (key : KeyBytes) : Nat :=
  ofBE key.toList

/-- Decode with pinned EthLib and write a regular scalar in the native little-endian format. -/
def reference (key : KeyBytes) : Option KeyBytes :=
  (SecretKey.fromBytes (packBytes key)).toOption.map fun scalar => toLE 32 scalar.val.val

def status (key : KeyBytes) : BitVec 64 :=
  if (reference key).isSome then 0 else 4

private theorem fromBytesBE (key : KeyBytes) :
    Fr.fromBytesBE key =
      if keyValue key < Fr.modulus then .ok (Fr.ofNat (keyValue key))
      else .error .nonCanonicalFieldElement := by
  unfold Fr.fromBytesBE
  rw [EthLib.Base.size_packBytes, if_neg (by decide : ¬ (32 : Nat) ≠ 32), Montgomery.ofBytesBE_eq]
  have bytes : (List.ofFn (n := 32) fun i => (packBytes key)[0 + i.val]!) = key.toList := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [List.getElem_ofFn, Nat.zero_add]
    rw [getElem!_pos (packBytes key) k (by simpa using hk)]
    rfl
  change (match (if ofBE (List.ofFn (n := 32) fun i => (packBytes key)[0 + i.val]!) < Fr.modulus
      then some (Fr.ofNat (ofBE (List.ofFn (n := 32) fun i => (packBytes key)[0 + i.val]!))) else none :
        Option Fr) with
    | some value => Except.ok value
    | none => Except.error BlsError.nonCanonicalFieldElement) = _
  rw [bytes]
  unfold keyValue
  by_cases bound : ofBE key.toList < Fr.modulus
  · simp only [if_pos bound]
  · simp only [if_neg bound]

theorem reference_valid (key : KeyBytes) (nonzero : keyValue key ≠ 0)
    (bound : keyValue key < Fr.modulus) :
    reference key = some (toLE 32 (keyValue key)) := by
  have value := Fr.val_ofNat_of_lt bound
  have scalar : Fr.ofNat (keyValue key) ≠ 0 := by
    intro vanishes
    exact nonzero (value.symm.trans ((congrArg Fr.val vanishes).trans Fr.val_zero))
  simp only [reference, SecretKey.fromBytes, EthLib.Base.exactBytes?_packBytes, fromBytesBE,
    if_pos bound, dif_neg scalar, Except.toOption, Option.map_some, value]

theorem reference_invalid (key : KeyBytes) (invalid : keyValue key = 0 ∨ Fr.modulus ≤ keyValue key) :
    reference key = none := by
  unfold reference SecretKey.fromBytes
  simp only [EthLib.Base.exactBytes?_packBytes, fromBytesBE]
  by_cases bound : keyValue key < Fr.modulus
  · have h := invalid.resolve_right (Nat.not_le.mpr bound)
    have scalar : Fr.ofNat (keyValue key) = 0 := Fr.val_injective ((Fr.val_ofNat_of_lt bound).trans (h.trans Fr.val_zero.symm))
    simp [bound, scalar, Except.toOption]
  · simp [bound, Except.toOption]

theorem reference_eq (key : KeyBytes) :
    reference key =
      if keyValue key ≠ 0 ∧ keyValue key < Fr.modulus then some (toLE 32 (keyValue key)) else none := by
  by_cases valid : keyValue key ≠ 0 ∧ keyValue key < Fr.modulus
  · rw [if_pos valid, reference_valid key valid.1 valid.2]
  · refine (reference_invalid key ?_).trans (if_neg valid).symm
    by_cases nz : keyValue key = 0
    · exact Or.inl nz
    · exact Or.inr (Nat.le_of_not_gt (fun bound => valid ⟨nz, bound⟩))

end Crypto.BlsSecretKey
