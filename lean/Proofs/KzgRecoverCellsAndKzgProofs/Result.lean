import Proofs.KzgRecoverCellsAndKzgProofs.Missing
import Proofs.KzgFk20.Reference
import Proofs.KzgBatchImages.ArrayLengths

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Crypto.Reference.KzgCellIndices
open EthLib.Cryptography.Kzg (CosetEvals Cell KZGProof KzgError fftField
  cosetFftField recoverPolynomialcoeff recoverCellsAndKzgProofs
  cellToCosetEvals computeCellsAndKzgProofsPolynomialcoeff constructVanishingPolynomial)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)
open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Bls (Fr)
open BatchResult

open BatchImages.ArrayLengths (fft_size shift_size parsed_size)

private theorem coset_size (a b : Array Fr) (inv : Bool) : (cosetFftField a b inv).size = a.size := by
  cases inv <;> simp only [cosetFftField, Bool.false_eq_true, if_false, if_true,
    shift_size, fft_size]

private theorem inverse_size (a : Array Fr) : (Fr.batchInverse a).size = a.size := by
  have aux (pre : Fr) (xs : List Fr) : (Fr.batchInverseAux pre xs).1.length = xs.length := by
    induction xs generalizing pre with
    | nil => rfl
    | cons x xs ih =>
      rw [Fr.batchInverseAux]
      split <;> simp only [List.length_cons, ih]
  rw [Fr.batchInverse, List.size_toArray, aux, Array.length_toList]

private theorem extract_width (a : Array Fr) (sz : a.size = 8192) :
    ∃ x : Vector Fr 4096, a.extract 0 FIELD_ELEMENTS_PER_BLOB = x.toArray := by
  have eq : (a.extract 0 FIELD_ELEMENTS_PER_BLOB).size = 4096 := by
    rw [Array.size_extract, sz]
    rfl
  exact ⟨⟨_,eq⟩,rfl⟩

theorem coefficients (indices : List IndexBytes) (cells : Array CosetEvals)
    (count : cells.size = indices.length) (lo : 64 ≤ indices.length)
    (valid : check indices = .ok) (order : badOrder (indices.map indexValue) = false) :
    ∃ coeff : Vector Fr 4096,
      recoverPolynomialcoeff (indices.map indexValue).toArray cells = .ok coeff.toArray := by
  obtain ⟨p,hp,plen⟩ := zero_polynomial indices lo valid order
  unfold missing at hp
  rw [recoverPolynomialcoeff, if_neg (by simp [count])]
  dsimp only
  rw [hp]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  apply extract_width
  simp only [coset_size, inverse_size, Array.size_zipWith, fft_size,
    bitReversalPermutation, Array.size_ofFn, Vector.size_toArray, plen]
  rfl

def output (v : Input) (coeff : Vector Fr 4096) : Array Cell × Array KZGProof :=
  (EthLib.Cryptography.Kzg.cellsOfExtendedEvaluations
    (EthLib.Cryptography.Kzg.extendedEvaluations coeff.toArray),
    Fk20.proofs (Fk20.padded v.setup coeff))

/-- With strictly ascending, in-range indices and canonical cells, recovery
passes exactly 4096 coefficients to the existing FK20 specification. -/
theorem reference_fk20 (v : Input) (space : required 0 ≤ v.capacity)
    (lengths : v.cells.size = v.indices.length)
    (lo : 64 ≤ v.indices.length) (hi : v.indices.length ≤ 128)
    (valid : check v.indices = .ok) (order : badOrder (v.indices.map indexValue) = false)
    (cells : Array CosetEvals) (decoded : v.cells.mapM cellToCosetEvals = .ok cells) :
    ∃ coeff : Vector Fr 4096,
      recoverPolynomialcoeff (v.indices.map indexValue).toArray cells = .ok coeff.toArray ∧
      reference v = (0, some (output v coeff)) := by
  obtain ⟨coeff,hc⟩ := coefficients v.indices cells ((parsed_size _ _ decoded).trans lengths) lo valid order
  refine ⟨coeff,hc,?_⟩
  apply (BatchResult.success _ _).mpr
  refine ⟨space,?_⟩
  rw [check_upstream] at valid
  have ok : upstreamRejects v.indices = false := by
    cases h : upstreamRejects v.indices <;> simp_all
  rw [badOrder_upstream] at order
  unfold upstreamRejects at ok
  have few : ¬ (v.indices.map indexValue).toArray.size < CELLS_PER_EXT_BLOB / 2 := by
    simpa only [show CELLS_PER_EXT_BLOB / 2 = 64 from rfl, List.size_toArray,
      List.length_map, Nat.not_lt] using lo
  have many : ¬ (v.indices.map indexValue).toArray.size > CELLS_PER_EXT_BLOB := by
    simpa only [show CELLS_PER_EXT_BLOB = 128 from rfl, List.size_toArray,
      List.length_map, gt_iff_lt, Nat.not_lt] using hi
  rw [recoverCellsAndKzgProofs, if_neg (by simp [lengths]), if_neg few, if_neg many,
    if_neg (by rw [ok]; decide), if_neg (by rw [order]; decide)]
  simp only [decoded, bind, Except.bind, hc]
  exact Fk20.reference_eq v.setup coeff

#print axioms coefficients
#print axioms reference_fk20

end Crypto.Kzg.RecoverCellsAndKzgProofs
