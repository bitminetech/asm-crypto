import Reference.KzgInterpolate
import Proofs.KzgFft.Values
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.Interpolate
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encoded_canonical)
open Crypto.Kzg.Fft (Represents Canonical Reversed cells values permute permute_eq read_encoded decoded)
open Crypto.Kzg.RootsOfUnity (Prefix reference_at decode_reference_at decode_encode)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeRootsOfUnity fftField size_computeRootsOfUnity)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)

def coefficients (v : List Nat) : List Nat :=
  (fftField (bitReversalPermutation (v.map decodeValue).toArray)
    (computeRootsOfUnity 64) true).toList.map encodeValue

def table : Vector Fr 64 := ⟨computeRootsOfUnity 64, size_computeRootsOfUnity _⟩

variable {r a : Region} {m t : Arm64.Memory}

theorem prefix_cells {p : Address} {m n : Arm64.Memory}
    (valid : (RootsOfUnity.outputRegion p 64).Valid)
    (h : Prefix m p 64 64)
    (keep : ∀ q, (RootsOfUnity.outputRegion p 64).Contains q → n.cells q = m.cells q) :
    Prefix n p 64 64 := by
  intro i hi
  have same := Crypto.Kzg.FrPow.RISCV64.block_read_same (RootsOfUnity.element p i)
    (RootsOfUnity.element_valid valid hi) (by rfl : 32 ≤ (RootsOfUnity.element p i).bytes)
    (fun q hit => keep q (RootsOfUnity.element_contains valid hi hit))
  exact (congrArg Crypto.P256.ModAdd.Words.value same).trans (h i hi)

theorem table_rep (h : Prefix m a.base 64 64) : Represents (cells a m) table := by
  intro i hi
  have e := decode_reference_at 64 ⟨i,hi⟩
  rw [reference_at,decode_encode] at e
  exact (h i hi).trans (congrArg encodeValue e)

theorem canonical_table (h : Prefix m a.base 64 64) : Canonical a m 64 :=
  fun i hi => (table_rep h i hi).trans_lt (encoded_canonical _)

theorem canonical_reversal (h : Reversed r m t 6) (c : Canonical r m 64) :
    Canonical r t 64 :=
  fun i hi => (h.read ⟨i,hi⟩).trans_lt (c _ (Crypto.KzgBitReversal.reversed 6 ⟨i,hi⟩).isLt)

theorem result (h : Reversed r m t 6) (c : Canonical r m 64)
    (b : Prefix t a.base 64 64) :
    Fft.reference (words r t 0 64) (words a t 0 64) true =
      coefficients (words r m 0 64) := by
  rw [read_encoded (h.rep c.rep),read_encoded (table_rep b),read_encoded c.rep,
    Fft.reference,coefficients,decoded,decoded,decoded,permute_eq]
  rfl

def inverseShift (h : Nat) := encodeValue (decodeValue h).inverse

theorem interpolate (v : List Nat) (h : Nat) (size : v.length = 64) :
    reference v h = .ok (ShiftVals.referenceResidues (coefficients v).toArray (inverseShift h)).toList := by
  have len : (v.map decodeValue).toArray.size = EthLib.Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_CELL := by
    rw [List.size_toArray,List.length_map,size]
    rfl
  simp [reference, EthLib.Cryptography.Kzg.interpolateCosetEvals, len, coefficients,
    ShiftVals.referenceResidues, inverseShift, Function.comp_def,
    FrInverse.decode_encodeValue, ← Array.toList_map, Except.map]
  rfl

#print axioms interpolate
#print axioms result
end Crypto.Kzg.Interpolate
