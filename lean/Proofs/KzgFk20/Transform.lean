import Proofs.KzgFk20.Projective
import Proofs.KzgFk20.Reference
import Proofs.KzgG1Fft.Results
import Proofs.KzgBitReversal.EthLib
import Proofs.KzgExtendedCells.Cells

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace Crypto.Kzg.Fk20
open Crypto.Kzg.G1Fft (cells pointSlot factors asVector Output Canonical Curve Reversed)
open Crypto.KzgBitReversal (Index reversed reference_eq_ethlib)
open EthLib.Cryptography.Kzg (TrustedSetup KZGProof fftG1 computeRootsOfUnity compressG1)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)
open EthLib.Cryptography.Bls (Fr G1)
open Crypto.Baseline (Region Address)
open Crypto.BlsG1Double (readPoint)

def proofSlot (a : Region) (i : Nat) := Crypto.HMACSHA256.regionSlice a (48 * i) 48

def readProof (a : Region) (m : Arm64.Memory) (i : Nat) : KZGProof :=
  ⟨(Crypto.BlsFpNeg.ARM64.readWords m (proofSlot a i).base).bytes⟩

def readProofs (a : Region) (m : Arm64.Memory) : Array KZGProof :=
  Array.ofFn fun i : Index 7 => readProof a m i.val

def encoded (a : Region) (m : Arm64.Memory) (i : Nat) : KZGProof :=
  ⟨Crypto.BlsG1Compress.reference (readPoint m (pointSlot a i).base)⟩

def Compressed (a : Region) (m : Arm64.Memory) :=
  Array.ofFn fun i : Index 7 => encoded a m i.val

variable {m t u : Arm64.Memory} {a r : Region} {st : TrustedSetup} {x : Vector Fr 4096}

theorem permute_array (w : Array Point) (h : w.size = 2^7) :
    bitReversalPermutation w = Array.ofFn (fun i : Index 7 =>
      w[(reversed 7 i).val]'(by rw [h];exact (reversed 7 i).isLt)) := by
  let f : Index 7 → Point := fun i => w[i.val]'(by rw [h];exact i.isLt)
  have eq : Array.ofFn f = w := by
    apply Array.ext
    · rw [Array.size_ofFn,h]
    · intro i hi hj
      simp only [f,Array.getElem_ofFn]
  exact (congrArg bitReversalPermutation eq.symm).trans (reference_eq_ethlib f).symm

theorem transform (source : (asVector 7 (cells a m)).toArray = padded st x)
    (roots : (asVector 7 (factors r m)).toArray = computeRootsOfUnity 128)
    (fft : Output 7 (cells a m) (factors r m) (cells a t))
    (rev : Reversed a t u 7) :
    Compressed a u = proofs (padded st x) := by
  unfold Output at fft
  rw [source,roots] at fft
  obtain ⟨size,all⟩ := fft
  unfold G1Fft.reference at size all
  unfold proofs
  rw [permute_array _ size]
  apply Array.ext
  · simp [Compressed]
  · intro i hi hj
    have lt : i < 2^7 := by simpa [Compressed] using hi
    let j : Index 7 := reversed 7 ⟨i,lt⟩
    obtain ⟨_,p,hp,eq⟩ := all j
    rw [Array.getElem?_eq_getElem (by rw [size];exact j.isLt)] at hp
    cases Option.some.inj hp
    simp only [Compressed,Array.getElem_ofFn,Array.getElem_map,encoded]
    rw [rev.read ⟨i,lt⟩]
    exact congrArg (fun b => (⟨b⟩ : KZGProof)) (compress_projective eq)

theorem permuted_canonical (h : Canonical a t 128) (rev : Reversed a t u 7) :
    Canonical a u 128 := by
  intro i hi
  rw [rev.read ⟨i,hi⟩]
  exact h _ (reversed 7 ⟨i,hi⟩).isLt

theorem table_values (h : RootsOfUnity.Prefix m r.base 128 128) :
    (asVector 7 (factors r m)).toArray = computeRootsOfUnity 128 := by
  apply Array.ext
  · rw [Vector.size_toArray, EthLib.Cryptography.Kzg.size_computeRootsOfUnity]
    rfl
  · intro i hi hj
    have lt : i < 128 := by simpa only [Vector.size_toArray] using hi
    have e := RootsOfUnity.decode_reference_at 128 ⟨i,lt⟩
    simp only [asVector,Vector.getElem_toArray,Vector.getElem_ofFn,factors]
    rw [RootsOfUnity.reference_at,RootsOfUnity.decode_encode] at e
    have same : Fft.cells r m i = FrInverse.encodeValue (Fr.powNat (RootsOfUnity.root 128) i) := h i lt
    rw [same,FrInverse.decode_encodeValue]
    exact e

#print axioms transform
end Crypto.Kzg.Fk20
