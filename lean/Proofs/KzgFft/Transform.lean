import Proofs.KzgFft.Stage
import Proofs.KzgBitReversal.EthLib
import Proofs.KzgFrInverse.Scalar

namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (fftField fftFieldIter fftStages)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue)
open Crypto.KzgBitReversal (Index reversed reference_eq_ethlib)

variable {n k : Nat}

def permute (x : Vector Fr (2^k)) := Vector.ofFn fun i => x[reversed k i]

def rootIndex (n i : Nat) (inverse : Bool) := if inverse then (n-i)%n else i

theorem rootIndex_lt (i : Fin n) (inverse : Bool) : rootIndex n i.val inverse < n := by
  unfold rootIndex
  split
  · exact Nat.mod_lt _ (Nat.zero_le i.val |>.trans_lt i.isLt)
  exact i.isLt

def table (roots : Vector Fr n) (inverse : Bool) : Vector Fr n :=
  Vector.ofFn fun i => roots[rootIndex n i.val inverse]'(rootIndex_lt i inverse)

def normalize (x : Vector Fr n) (inverse : Bool) : Vector Fr n :=
  if inverse then x.map (· * (Fr.ofNat n).inverse) else x

def transform (x roots : Vector Fr (2^k)) (inverse : Bool) :=
  normalize (fftStages (table roots inverse) k (permute x) 1 (Nat.mul_one _).symm) inverse

theorem permute_eq (x : Vector Fr (2^k)) :
    (permute x).toArray = bitReversalPermutation x.toArray := by
  have eq := reference_eq_ethlib (bits := k) (fun i => x[i])
  have e : Array.ofFn (fun i : Index k => x[i]) = x.toArray := by
    apply Array.ext
    · simp
    · intro i hi hj
      rw [Array.getElem_ofFn]
      rfl
  rw [e] at eq
  exact eq

private theorem reindex {w : Nat} (eq : w = 2^k) (roots x : Vector Fr (2^k))
    (a : roots.toArray.size = w) (b : x.toArray.size = w) (e : w = 2^k * 1) :
    (fftStages (n := w) ⟨roots.toArray,a⟩ k ⟨x.toArray,b⟩ 1 e).toArray =
      (fftStages roots k x 1 (Nat.mul_one _).symm).toArray := by
  subst w
  rfl

theorem iter_eq (x roots : Vector Fr (2^k)) :
    fftFieldIter x.toArray roots.toArray =
      (fftStages roots k (permute x) 1 (Nat.mul_one _).symm).toArray := by
  have eq : x.toArray.size = 2 ^ x.toArray.size.log2 ∧ roots.toArray.size = x.toArray.size := by
    simp [Nat.log2_two_pow]
  rw [fftFieldIter,dif_pos eq]
  simp only [Vector.size_toArray,Nat.log2_two_pow,← permute_eq]
  exact reindex x.size_toArray roots (permute x) _ _ _

theorem table_forward (roots : Vector Fr n) : table roots false = roots := by
  apply Vector.ext
  intro i hi
  simp only [table,Vector.getElem_ofFn]
  rfl

theorem table_inverse (roots : Vector Fr n) :
    (table roots true).toArray = Array.ofFn (n := roots.toArray.size) fun i =>
      roots.toArray[(roots.toArray.size-i.val)%roots.toArray.size]'(Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)) := by
  apply Array.ext
  · simp
  · intro i hi hj
    simp [table,rootIndex]

theorem transform_eq (x roots : Vector Fr (2^k)) (inverse : Bool) :
    (transform x roots inverse).toArray = fftField x.toArray roots.toArray inverse := by
  cases inverse
  · simp only [transform,normalize,Bool.false_eq_true,if_false,table_forward,fftField,iter_eq]
  · simp only [transform,normalize,if_true,fftField,← table_inverse,iter_eq,Vector.toArray_map]
    simp only [Vector.size_toArray]

#print axioms transform_eq
end Crypto.Kzg.Fft
