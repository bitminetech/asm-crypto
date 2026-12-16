import Reference.KzgCosetFft
import Proofs.KzgShiftVals.Arithmetic
import Proofs.KzgFft.Request

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Crypto.Kzg.CosetFft

open Crypto.Kzg.FrInverse (decodeValue encodeValue decode_encodeValue encoded_canonical)
open Crypto.Kzg.BatchInverse (words words_length residue)
open Crypto.Kzg.QuotientInDomain (get_words)
open Crypto.Kzg.Fft (Request Canonical cells)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (cosetFftField shiftVals fftField)
open EthLib.Cryptography.Kzg.Constants (PRIMITIVE_ROOT_OF_UNITY)

def factor (inverse : Bool) : Nat :=
  if inverse then 0x66d0f1e660ec4796f8b356e005810db9e6b5824adb6cc6dadb6db6dadb6db6dc
  else 0x351332208fc5a8c4ff9c57876f8457b017e363d300189c0f0000000efffffff1

theorem factor_lt (i : Bool) : factor i < FrSub.modulus := by cases i <;> decide +kernel

theorem forward_factor : decodeValue (factor false) = Fr.ofNat PRIMITIVE_ROOT_OF_UNITY := by
  decide +kernel

theorem inverse_factor : decodeValue (factor true) = (Fr.ofNat PRIMITIVE_ROOT_OF_UNITY).inverse := by
  decide +kernel

def shift (v : List Nat) (inv : Bool) :=
  (ShiftVals.referenceResidues v.toArray (factor inv)).toList

theorem forward (v roots : List Nat) :
    Fft.reference (shift v false) roots false = reference v roots false := by
  simp [Fft.reference, reference, cosetFftField, shift, ShiftVals.referenceResidues, forward_factor,
    List.map_map, Function.comp_def, decode_encodeValue, ← Array.toList_map]

theorem inverse (v roots : List Nat) :
    shift (Fft.reference v roots true) true = reference v roots true := by
  simp [Fft.reference, reference, cosetFftField, shift, ShiftVals.referenceResidues, inverse_factor,
    List.map_map, Function.comp_def, decode_encodeValue, ← Array.toList_map]

theorem shift_lookup (v : List Nat) (inv : Bool) (i : Nat) :
    (shift v inv)[i]? = v[i]?.map fun a =>
      encodeValue (decodeValue a * Fr.powNat (decodeValue (factor inv)) i) := by
  simpa [shift] using ShiftVals.reference_index v.toArray (factor inv) i

def answer (r : Request) (m : Arm64.Memory) :=
  reference (words r.state m 0 r.n) (words r.roots m 0 r.n) r.inverse

def Shifted (r : Request) (m t : Arm64.Memory) :=
  ∀ i, i < r.n → cells r.state t i =
    encodeValue (decodeValue (cells r.state m i) * Fr.powNat (decodeValue (factor r.inverse)) i)

variable {r : Request} {m t : Arm64.Memory}

theorem Shifted.canonical (h : Shifted r m t) : Canonical r.state t r.n :=
  fun i hi => (h i hi).trans_lt (encoded_canonical _)

theorem Shifted.output (h : Shifted r m t) :
    words r.state t 0 r.n = shift (words r.state m 0 r.n) r.inverse := by
  apply List.ext_getElem?
  intro i
  rw [shift_lookup]
  by_cases fit : i < r.n
  · rw [List.getElem?_eq_getElem (by simpa [words_length] using fit),
        List.getElem?_eq_getElem (by simpa [words_length] using fit), Option.map_some,
        get_words _ _ _ _ _ fit, get_words _ _ _ _ _ fit, Nat.zero_add]
    exact congrArg some (h i fit)
  · rw [List.getElem?_eq_none (by simpa [words_length] using Nat.le_of_not_lt fit),
        List.getElem?_eq_none (by simpa [words_length] using Nat.le_of_not_lt fit)]
    rfl

#print axioms forward
#print axioms inverse
end Crypto.Kzg.CosetFft
