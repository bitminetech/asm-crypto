import Reference.KzgFk20
import Reference.KzgG1Fft

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Fk20

open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (TrustedSetup Cell KZGProof computeCellsAndKzgProofsPolynomialcoeff
  cellsOfExtendedEvaluations extendedEvaluations compressG1 fftG1 computeRootsOfUnity)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)

abbrev Point := G1 Fp

def shift (st : TrustedSetup) (x : Vector Fr 4096) (e : Nat) : Point :=
  G1.msm (st.g1Monomial.toArray.extract 0 (4096 - 64 * (e+1)))
    (x.toArray.extract (64 * (e+1)) 4096)

def padded (st : TrustedSetup) (x : Vector Fr 4096) : Array Point :=
  (Array.range 63).map (shift st x) ++ Array.replicate 65 G1.zero

def proofs (a : Array Point) : Array KZGProof :=
  (bitReversalPermutation (fftG1 a (computeRootsOfUnity 128))).map fun p => ⟨compressG1 p⟩

variable (st : TrustedSetup) (x : Vector Fr 4096)

private theorem spawned {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

theorem padded_size : (padded st x).size = 128 := by simp [padded]

theorem padded_read (i : Nat) (hi : i < 128) :
    (padded st x)[i]'(by rw [padded_size];exact hi) =
      if i < 63 then shift st x i else G1.zero := by
  unfold padded
  split
  · rw [Array.getElem_append_left (by simp;assumption)]
    simp
  · rw [Array.getElem_append_right (by simp;omega)]
    simp

theorem reference_eq :
    reference st x =
      .ok (cellsOfExtendedEvaluations (extendedEvaluations x.toArray),proofs (padded st x)) := by
  unfold reference computeCellsAndKzgProofsPolynomialcoeff
  simp only [spawned,Vector.size_toArray,Array.map_map,Function.comp_def,Array.size_map,Array.size_range]
  rfl

#print axioms reference_eq
end Crypto.Kzg.Fk20
