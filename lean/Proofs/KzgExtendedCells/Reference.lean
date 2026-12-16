import Reference.KzgExtendedCells
import Proofs.KzgFft.Values
import Reference.KzgFrToBytes
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ExtendedCells
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encoded_canonical)
open Crypto.Kzg.Fft (Represents Canonical Reversed cells values permute permute_eq read_encoded decoded)
open Crypto.Kzg.RootsOfUnity (Prefix reference_at decode_reference_at decode_encode)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeRootsOfUnity extendedEvaluations size_computeRootsOfUnity)

def table : Vector Fr 8192 := ⟨computeRootsOfUnity 8192, size_computeRootsOfUnity _⟩

variable {r a : Region} {m t : Arm64.Memory}

theorem prefix_cells {p : Address} {m n : Arm64.Memory}
    (valid : (RootsOfUnity.outputRegion p 8192).Valid)
    (h : Prefix m p 8192 8192)
    (keep : ∀ q, (RootsOfUnity.outputRegion p 8192).Contains q → n.cells q = m.cells q) :
    Prefix n p 8192 8192 := by
  intro i hi
  have same := Crypto.Kzg.FrPow.RISCV64.block_read_same (RootsOfUnity.element p i)
    (RootsOfUnity.element_valid valid hi) (by rfl : 32 ≤ (RootsOfUnity.element p i).bytes)
    (fun q hit => keep q (RootsOfUnity.element_contains valid hi hit))
  exact (congrArg Crypto.P256.ModAdd.Words.value same).trans (h i hi)

theorem table_rep (h : Prefix m a.base 8192 8192) : Represents (cells a m) table := by
  intro i hi
  have e := decode_reference_at 8192 ⟨i,hi⟩
  rw [reference_at,decode_encode] at e
  exact (h i hi).trans (congrArg encodeValue e)

theorem canonical_table (h : Prefix m a.base 8192 8192) : Canonical a m 8192 :=
  fun i hi => (table_rep h i hi).trans_lt (encoded_canonical _)


open Crypto.Kzg.Fft (transform transform_eq encoded)
open Crypto.Kzg.FrInverse (decode_encodeValue)
open Crypto.Kzg.QuotientInDomain (read_scalar)
open EthLib.Cryptography.Kzg (blsFieldToBytes cellsOfExtendedEvaluations)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)
open Crypto.ChaCha20 (readBytes)

def padded (x : Vector Fr 4096) : Vector Fr (2^13) :=
  ⟨x.toArray ++ Array.replicate 4096 Fr.zero, by simp⟩

def extended (x : Vector Fr 4096) : Vector Fr (2^13) :=
  permute (transform (padded x) table false)

theorem extended_eq (x : Vector Fr 4096) :
    (extended x).toArray = evaluations (encoded x) := by
  rw [extended,permute_eq,transform_eq,evaluations,decoded,extendedEvaluations,Vector.size_toArray]
  rfl

private theorem append_zeros {n k : Nat} (v : Vector Fr n) (i : Nat)
    (size : (v.toArray ++ Array.replicate n Fr.zero).size = k) (hi : i < k) :
    encodeValue ((⟨v.toArray ++ Array.replicate n Fr.zero,size⟩ : Vector Fr k)[i]) =
      if h : i < n then encodeValue v[i] else 0 := by
  rw [Vector.getElem_mk]
  by_cases h : i < n
  · rw [dif_pos h,Array.getElem_append_left (by simpa only [Vector.size_toArray] using h)]
    rfl
  · rw [dif_neg h,Array.getElem_append_right (by rw [Vector.size_toArray];omega),
      Array.getElem_replicate]
    decide +kernel

theorem padded_read (x : Vector Fr 4096) (i : Nat) (hi : i < 8192) :
    encodeValue ((padded x)[i]'hi) =
      if h : i < 4096 then encodeValue x[i] else 0 :=
  append_zeros x i (by simp) hi

theorem encoded_rep {n : Nat} (v : Vector Fr n) (e : words r m 0 n = encoded v) :
    Represents (cells r m) v := by
  intro i hi
  have hi' : i < (words r m 0 n).length := by rw [BatchInverse.words_length];exact hi
  have eq := List.getElem_of_eq e hi'
  rw [QuotientInDomain.get_words _ _ _ _ _ hi,Nat.zero_add] at eq
  simp only [Fft.encoded,List.getElem_map,Array.getElem_toList] at eq
  exact eq

theorem converted {u : Arm64.Memory} {x : Vector Fr 4096}
    (data : Represents (cells r m) (padded x)) (powers : Prefix m a.base 8192 8192)
    (fft : words r t 0 8192 = Fft.reference (words r m 0 8192) (words a m 0 8192) false)
    (bit : Reversed r t u 13) : Represents (cells r u) (extended x) := by
  apply bit.rep
  apply encoded_rep
  have h := read_encoded data
  exact fft.trans ((congrArg₂ (fun v b => Fft.reference v b false) h
    (read_encoded (table_rep powers))).trans (Fft.reference_output (padded x) table false).symm)

theorem serialized (m : Arm64.Memory) (p : Address) :
    toLE 32 (BatchInverse.residue m p) = readBytes m p 32 := by
  rw [read_scalar,EthLib.Base.ByteOrder.toLE_ofLE]

theorem encode_correct {v : Fr} {p q : Address}
    (h : BatchInverse.residue m p = encodeValue v)
    (result : toLE 32 (BatchInverse.residue t q) =
      FrToBytes.referenceBytes (toLE 32 (BatchInverse.residue m p))) :
    readBytes t q 32 = blsFieldToBytes v := by
  rw [← serialized,result,h]
  apply Vector.toList_inj.mp
  rw [FrToBytes.reference_layout,FrInverse.decode,ofLE_toLE,
    Nat.mod_eq_of_lt ((encoded_canonical v).trans (by decide)),decode_encodeValue]
  rfl

#print axioms converted
#print axioms encode_correct
end Crypto.Kzg.ExtendedCells
