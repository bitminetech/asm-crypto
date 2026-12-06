import Proofs.KzgBlobToPoly.ReferencePrefix

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.BlobToPoly

open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Kzg (KzgError)
open EthLib.Cryptography.Kzg.Constants (BYTES_PER_FIELD_ELEMENT)
open Crypto.Kzg.FrSub (ScalarBytes modulus)

private def batch (items : List Nat) : Vector UInt8 (items.length * BYTES_PER_FIELD_ELEMENT) :=
  ⟨(items.flatMap fun value => (toBE 32 value).toList).toArray, by
    simp only [List.size_toArray]
    induction items with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.flatMap_cons, List.length_append, Vector.length_toList, ih, List.length_cons,
        BYTES_PER_FIELD_ELEMENT]
      omega⟩

private def montgomeryOne := 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe

private def failureIndex : Except KzgError (Array ScalarBytes) → Option Nat
  | .error (.invalidFieldElement index) => index
  | _ => none

/-- Check empty input, exact two-element success, and first-invalid indices at both ends. -/
theorem reference_vectors :
    (reference (batch [])).toOption = some #[] ∧
    (reference (batch [1, 0])).toOption = some #[toLE 32 montgomeryOne, toLE 32 0] ∧
    failureIndex (reference (batch [modulus, 1])) = some 0 ∧
    failureIndex (reference (batch [1, modulus])) = some 1 := by
  decide +kernel

/-- A failing element and the bytes after it contribute nothing to the written prefix. -/
theorem prefix_vectors :
    writtenPrefix [toBE 32 modulus, toBE 32 1] = [] ∧
    writtenPrefix [toBE 32 1, toBE 32 modulus, toBE 32 0] = [toLE 32 montgomeryOne] ∧
    status [toBE 32 1, toBE 32 modulus, toBE 32 0] = 10 := by
  decide +kernel

end Crypto.Kzg.BlobToPoly
