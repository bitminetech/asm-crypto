import Proofs.Reference
import Reference.KzgFrFromDigest
import EthLib.Cryptography.Kzg.Core
import EthLib.Cryptography.Proofs.Bls.Fr

namespace Crypto.Kzg.Challenge

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofBE toBE toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open EthLib.Cryptography.Kzg.Constants

/-- Domain separation and the 16-byte degree encoding used by EthLib computeChallenge. -/
def transcriptPrefix : ByteArray :=
  FIAT_SHAMIR_PROTOCOL_DOMAIN ++ ⟨(toBE 16 FIELD_ELEMENTS_PER_BLOB).toArray⟩

/-- The transcript passed to EthLib's hash-to-field function by computeChallenge.
The wrapper's ByteList header is allocation metadata and is excluded from the hash. -/
def transcript (blob : Blob) (commitment : Bytes48) : ByteArray :=
  transcriptPrefix ++ ⟨blob.toArray⟩ ++ ⟨commitment.toArray⟩

/-- EthLib's published computeChallenge body, factored over the transcript. -/
def reference (blob : Blob) (commitment : Bytes48) : Fr :=
  Fr.hashToBlsField (transcript blob commitment)

/-- The wrapper agrees with the operational EthLib challenge, including all
commitments admitted by the typed upstream interface. -/
theorem reference_eq_computeChallenge (blob : Blob)
    (commitment : EthLib.Cryptography.Kzg.KZGCommitment) :
    reference blob commitment.bytes = EthLib.Cryptography.Kzg.computeChallenge blob commitment := rfl

/-- The same challenge in the little-endian Montgomery layout of FrElement. -/
def referenceBytes (blob : Blob) (commitment : Bytes48) : ScalarBytes :=
  toLE 32 ((reference blob commitment).val * 2 ^ 256 % modulus)

/-- The assembly result is the operational upstream challenge encoded as an FrElement. -/
theorem referenceBytes_eq_computeChallenge (blob : Blob) (commitment : Bytes48) :
    referenceBytes blob commitment =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge blob ⟨commitment⟩).val *
        2 ^ 256 % modulus) := by
  exact congrArg (fun challenge : Fr => toLE 32 (challenge.val * 2 ^ 256 % modulus))
    (reference_eq_computeChallenge blob ⟨commitment⟩)

def message (blob : Blob) (commitment : Bytes48) : Crypto.Reference.ByteList :=
  ⟨131200, 24, transcript blob commitment⟩

theorem prefix_size : transcriptPrefix.size = 32 := by decide +kernel

theorem message_size (blob : Blob) (commitment : Bytes48) :
    (message blob commitment).bytes.size = 131152 := by
  simp [message, transcript, ByteArray.size_append, prefix_size, BYTES_PER_BLOB,
    BYTES_PER_FIELD_ELEMENT, FIELD_ELEMENTS_PER_BLOB]

theorem message_well_formed (blob : Blob) (commitment : Bytes48) :
    (message blob commitment).WellFormed := by
  have length := message_size blob commitment
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 131200 ∧ _ ≤ 131200 - 24
  exact ⟨by decide, by decide, by decide, length.le.trans (by decide)⟩

theorem digest_call_result (blob : Blob) (commitment : Bytes48) :
    Crypto.Kzg.FrFromDigest.referenceBytes (Crypto.Reference.sha256 (message blob commitment)).2 =
      referenceBytes blob commitment := by
  have bound : (transcript blob commitment).size < 2 ^ 61 := by
    change (message blob commitment).bytes.size < 2 ^ 61
    rw [message_size]
    decide
  let payload := transcript blob commitment
  have digest :
      (Crypto.Reference.sha256 (message blob commitment)).2 =
        EthLib.Cryptography.Hash.Sha256.hash32 payload := by
    change (if 2 ^ 61 ≤ payload.size then _ else _) = _
    exact if_neg (Nat.not_le.mpr bound)
  have hashBytes :
      (EthLib.Cryptography.Hash.Sha256.hash32 payload).toList =
        (EthLib.Cryptography.Hash.sha256 payload).data.toList := rfl
  rw [digest]
  unfold Crypto.Kzg.FrFromDigest.referenceBytes Crypto.Kzg.FrFromDigest.referenceValue
    Crypto.Kzg.FrFromDigest.digestValue referenceBytes reference Fr.hashToBlsField
  rw [hashBytes, Fr.val_ofNat]
  have modulusEq : Fr.modulus = modulus := rfl
  rw [modulusEq, Nat.mod_mul_mod]

end Crypto.Kzg.Challenge
