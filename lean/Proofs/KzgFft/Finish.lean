import Proofs.KzgFft.Scale

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (fftStages fftStage)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue)

variable {k n i d s : Nat} {a b : Cells}

def PartialNormalize (x : Vector Fr (2^k)) (i : Nat) (a : Cells) :=
  ∀ (j : Nat) (hj : j < 2^k), a j = encodeValue
    (if j < i then x[j] * scale k else x[j])

theorem Represents.normalize_start {x : Vector Fr (2^k)} (r : Represents a x) :
    PartialNormalize x 0 a := by
  intro j hj
  rw [if_neg (Nat.not_lt_zero _)]
  exact r j hj

theorem PartialNormalize.input {x : Vector Fr (2^k)} (p : PartialNormalize x i a)
    (hi : i < 2^k) : a i = encodeValue x[i] := by
  rw [p _ hi,if_neg (Nat.lt_irrefl i)]

theorem PartialNormalize.advance {x : Vector Fr (2^k)} (p : PartialNormalize x i a)
    (hi : i < 2^k) (write : b i = encodeValue (x[i] * scale k))
    (other : ∀ j, j < 2^k → j ≠ i → b j = a j) : PartialNormalize x (i+1) b := by
  intro j hj
  by_cases eq : j = i
  · subst j
    rw [if_pos (Nat.lt_succ_self _),write]
  · rw [other _ hj eq,p _ hj,if_congr (show j < i+1 ↔ j < i by omega) rfl rfl]

theorem PartialNormalize.finish {x : Vector Fr (2^k)} (p : PartialNormalize x (2^k) a) :
    Represents a (normalize x true) := by
  intro j hj
  rw [p _ hj,if_pos hj]
  simp [normalize,scale]

def encoded (x : Vector Fr n) := x.toArray.toList.map encodeValue

theorem decoded (x : Vector Fr n) : ((encoded x).map decodeValue).toArray = x.toArray := by
  simp [encoded,List.map_map,Function.comp_def,decode_encodeValue]

theorem reference_output (x roots : Vector Fr (2^k)) (inverse : Bool) :
    encoded (transform x roots inverse) = reference (encoded x) (encoded roots) inverse := by
  rw [reference,decoded,decoded,encoded,transform_eq]

theorem sizeAt (total : d+s = k) : 2^k = 2^s * 2^d := by
  rw [← Nat.pow_add,Nat.add_comm,total]

theorem stageSize (total : d+(s+1) = k) : 2^k = 2^s * (2 * 2^d) := by
  rw [← Nat.mul_assoc,← Nat.pow_succ,← Nat.pow_add,Nat.add_comm,total]

def remaining (roots x : Vector Fr (2^k)) (total : d+s = k) :=
  fftStages roots s x (2^d) (sizeAt total)

theorem remaining_next (roots x : Vector Fr (2^k)) (total : d+(s+1) = k) :
    remaining roots x total =
    remaining roots (fftStage roots x (2^s) (2^d) (stageSize total))
      (show d+1+s = k by omega) := by
  unfold remaining
  rw [fftStages]
  congr 1
  rw [Nat.pow_succ']

theorem remaining_done (roots x : Vector Fr (2^k)) (total : d+0 = k) :
    remaining roots x total = x := by rw [remaining,fftStages]

#print axioms PartialNormalize.advance
#print axioms reference_output
#print axioms remaining_next
end Crypto.Kzg.Fft
