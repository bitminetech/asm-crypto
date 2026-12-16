import Reference.KzgEvalToCoeff
import Proofs.KzgFft.Values
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.EvalToCoeff
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encoded_canonical)
open Crypto.Kzg.Fft (Represents Canonical Reversed cells values permute permute_eq read_encoded decoded)
open Crypto.Kzg.RootsOfUnity (Prefix reference_at decode_reference_at decode_encode)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeRootsOfUnity polynomialEvalToCoeff size_computeRootsOfUnity)

def table : Vector Fr 4096 := ⟨computeRootsOfUnity 4096, size_computeRootsOfUnity _⟩

variable {r a : Region} {m t : Arm64.Memory}

theorem prefix_cells {p : Address} {m n : Arm64.Memory}
    (valid : (RootsOfUnity.outputRegion p 4096).Valid)
    (h : Prefix m p 4096 4096)
    (keep : ∀ q, (RootsOfUnity.outputRegion p 4096).Contains q → n.cells q = m.cells q) :
    Prefix n p 4096 4096 := by
  intro i hi
  have same := Crypto.Kzg.FrPow.RISCV64.block_read_same (RootsOfUnity.element p i)
    (RootsOfUnity.element_valid valid hi) (by rfl : 32 ≤ (RootsOfUnity.element p i).bytes)
    (fun q hit => keep q (RootsOfUnity.element_contains valid hi hit))
  exact (congrArg Crypto.P256.ModAdd.Words.value same).trans (h i hi)

theorem table_rep (h : Prefix m a.base 4096 4096) : Represents (cells a m) table := by
  intro i hi
  have e := decode_reference_at 4096 ⟨i,hi⟩
  rw [reference_at,decode_encode] at e
  exact (h i hi).trans (congrArg encodeValue e)

theorem canonical_table (h : Prefix m a.base 4096 4096) : Canonical a m 4096 :=
  fun i hi => (table_rep h i hi).trans_lt (encoded_canonical _)

theorem canonical_reversal (h : Reversed r m t 12) (c : Canonical r m 4096) :
    Canonical r t 4096 :=
  fun i hi => (h.read ⟨i,hi⟩).trans_lt (c _ (Crypto.KzgBitReversal.reversed 12 ⟨i,hi⟩).isLt)

theorem result (h : Reversed r m t 12) (c : Canonical r m 4096)
    (b : Prefix t a.base 4096 4096) :
    Fft.reference (words r t 0 4096) (words a t 0 4096) true =
      reference (words r m 0 4096) := by
  rw [read_encoded (h.rep c.rep),read_encoded (table_rep b),read_encoded c.rep,
    Fft.reference,reference,decoded,decoded,decoded,permute_eq]
  rfl

#print axioms result
end Crypto.Kzg.EvalToCoeff
