import Proofs.KzgVerifyCellKzgProofBatch.InterpolationInner
import Proofs.KzgVerifyCellKzgProofBatch.ShiftProgress
import Proofs.KzgVerifyCellKzgProofBatch.CellValues

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals interpolateCosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (residue words words_length slot)
open FrInverse (encodeValue)
open CellRow (make Holds)
open Table (Room)

variable {l : Layout} {v : Input} {k : Stack} {i j : Nat} {m t : Arm64.Memory}
  {y : CosetEvals} {coeff : Array Fr} {h : Fr} {r table inverse : Region}

attribute [local irreducible] words

theorem input (held : Holds (make l v i) m y) :
    words (make l v i).poly m 0 64 = y.toList.map encodeValue := by
  exact (Fft.read_encoded held.canonical.rep).trans
    (congrArg (fun a => a.toList.map encodeValue) held.result.symm)

theorem coefficient {n : Nat} (out : words r t 0 n = coeff.toList.map encodeValue)
    (len : coeff.size = n) (lt : j < n) :
    residue t (slot r j).base = encodeValue (coeff[j]'(lt.trans_eq len.symm)) := by
  have atj := congrArg (fun xs => xs[j]?) out
  simp only [List.getElem?_eq_getElem (by rw [words_length];exact lt :
      j < (words r t 0 n).length), List.getElem?_eq_getElem
      (by simp [len,lt] : j < (coeff.toList.map encodeValue).length),
    Option.some.injEq,List.getElem_map,Array.getElem_toList,
    QuotientInDomain.get_words _ _ _ _ _ lt,Nat.zero_add] at atj
  exact atj

#print axioms input
#print axioms coefficient
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
