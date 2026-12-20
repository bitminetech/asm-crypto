import Proofs.KzgVerifyCellKzgProofBatch.Interpolation
import Proofs.KzgVerifyCellKzgProofBatch.Result

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch

open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals KzgError cellToCosetEvals
  TrustedSetup verifyCellKzgProofBatchImpl computeVerifyCellKzgProofBatchChallenge
  computePowers uncompressG1 g1LincombPoints rootsOfUnityBrp size_rootsOfUnityBrp)
open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Bls (Fr G1 Fp pairingCheck)
open EthLib.Base (distinctPlaces firstRepeatIndex)
open Crypto.Reference.KzgCellIndices
open BatchImages.ArrayLengths (parsed_size)
open BatchResult

def weights (m : Nat) (positions : Array Nat) (powers : Array Fr) :=
  (positions.zip powers).foldl (init := Array.replicate m Fr.zero)
    fun totals (i, p) => totals.modify i (· + p)

theorem weights_size (m : Nat) (positions : Array Nat) (powers : Array Fr) :
    (weights m positions powers).size = m := by
  let add := fun (totals : Array Fr) (e : Nat × Fr) => totals.modify e.1 (· + e.2)
  have same (es : List (Nat × Fr)) (a : Array Fr) : (es.foldl add a).size = a.size := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons, ih]; simp [add]
  unfold weights
  rw [← Array.foldl_toList]
  exact (same _ _).trans (Array.size_replicate ..)

def shiftAt (i : Nat) : Except KzgError Fr :=
  let domain := rootsOfUnityBrp FIELD_ELEMENTS_PER_EXT_BLOB
  if h : FIELD_ELEMENTS_PER_CELL * i < domain.size then .ok domain[FIELD_ELEMENTS_PER_CELL * i]
  else .error (.cellIndexOutOfBounds i)

theorem shift_valid (i : Nat) (hi : i < 128) : ∃ y, shiftAt i = .ok y := by
  have lt : FIELD_ELEMENTS_PER_CELL * i < (rootsOfUnityBrp FIELD_ELEMENTS_PER_EXT_BLOB).size := by
    rw [size_rootsOfUnityBrp]
    change 64 * i < 8192
    omega
  simp only [shiftAt, dif_pos lt]
  exact ⟨_, rfl⟩

def equation (setup : TrustedSetup) (cs : Array KZGCommitment) (positions indices : Array Nat)
    (es : Array CosetEvals) (ps : Array KZGProof) : Except KzgError Bool := do
  let r := computeVerifyCellKzgProofBatchChallenge cs positions indices es ps
  let powers := computePowers r indices.size
  let proofs ← ps.mapM (uncompressG1 ·.bytes)
  let left ← g1LincombPoints proofs powers
  let points ← cs.mapM (uncompressG1 ·.bytes)
  let commitments ← g1LincombPoints points (weights cs.size positions powers)
  let shifts ← indices.mapM shiftAt
  let sum ← (shifts.zip (es.zip powers)).foldlM
    (fun acc (h, values, p) => interpolateStep acc h values p) (Array.replicate 64 Fr.zero)
  let interpolant ← g1LincombPoints (setup.g1Monomial.toArray.extract 0 64) sum
  let scaled ← g1LincombPoints proofs (Array.zipWith (fun p h => p * h ^ (Fr.ofNat 64)) powers shifts)
  let right := G1.add (G1.add commitments (G1.neg interpolant)) scaled
  return pairingCheck #[(left, setup.g2Monomial[64]), (right, G1.neg setup.g2Monomial[0])]

theorem core_equation (setup : TrustedSetup) (cs : Array KZGCommitment) (indices : Array Nat)
    (es : Array CosetEvals) (ps : Array KZGProof) (ni : indices.size = cs.size)
    (ne : es.size = cs.size) (np : ps.size = cs.size) :
    verifyCellKzgProofBatchImpl setup (scan cs.toList).1 (scan cs.toList).2 indices es ps =
      equation setup (scan cs.toList).1 (scan cs.toList).2 indices es ps := by
  rw [scan_upstream]
  have n := (distinct_sizes cs.toList).2.trans Array.length_toList
  have good : ¬ (distinctPlaces cs.toList).2.any (· ≥ (distinctPlaces cs.toList).1.size) = true := by
    rw [Array.any_eq_true']
    rintro ⟨i, hit, large⟩
    exact Nat.not_le.mpr (distinct_indices cs.toList i hit) (of_decide_eq_true large)
  rw [verifyCellKzgProofBatchImpl, if_neg (not_not.mpr (ni.trans n.symm)),
    if_neg (not_not.mpr (ne.trans n.symm)), if_neg (not_not.mpr (np.trans n.symm)),
    if_neg good, unique_retained]
  rfl

theorem reference_pairing (v : Input) (space : required v.commitments.size ≤ v.capacity)
    (hc : v.cells.size = v.commitments.size) (hp : v.proofs.size = v.commitments.size)
    (hi : v.indices.length = v.commitments.size) (valid : check v.indices = .ok)
    (cs : Array KZGCommitment) (es : Array CosetEvals) (ps : Array KZGProof)
    (commitments : v.commitments.zipIdx.mapM readCommitment = .ok cs)
    (cells : v.cells.mapM cellToCosetEvals = .ok es)
    (proofs : v.proofs.zipIdx.mapM readProof = .ok ps) (result : Bool) :
    reference v = (0, some result) ↔
      equation v.setup (scan cs.toList).1 (scan cs.toList).2
        (v.indices.map indexValue).toArray es ps = .ok result := by
  have nc : cs.size = v.commitments.size := by simpa using parsed_size _ _ commitments
  have np : ps.size = v.proofs.size := by simpa using parsed_size _ _ proofs
  rw [reference_core v space hc hp hi valid cs es ps commitments cells proofs,
    core_equation _ _ _ _ _ (by simp [hi,nc]) ((parsed_size _ _ cells).trans (hc.trans nc.symm))
      (np.trans (hp.trans nc.symm))]

#print axioms weights_size
#print axioms shift_valid
#print axioms core_equation
#print axioms reference_pairing
end Crypto.Kzg.VerifyCellKzgProofBatch
