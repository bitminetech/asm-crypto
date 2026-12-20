import Proofs.KzgG1Lincomb.Total
import Proofs.KzgG1Fft.Group
import Proofs.KzgVerifyBlobKzgProofBatch.Result

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Projective
open Crypto.Kzg.G1Fft (Matches)
open Crypto.Kzg.G1Lincomb (Buckets put byte placed sweep shift acc ready foldFirst_step
  shift_next acc_step acc_result windows)
open EthLib.Cryptography.Bls (Fr G1)

variable {n w i : Nat} {p q : Vector Point n} {a b : Buckets} {s t : Point}

theorem identity : Matches G1.zero G1.zero := ⟨Or.inl rfl,Or.inl rfl,rfl⟩

def Related (p q : Vector Point n) := ∀ i (h : i < n), Matches p[i] q[i]

theorem insert (h : Related a b) (m : Matches s t) (d : Fin 256) :
    Related (put a s d) (put b t d) := by
  unfold put
  split
  · intro i hi
    by_cases eq : d.val = i
    · subst i
      simpa using (h d.val d.isLt).add m
    · simpa [Vector.getElem_set,eq] using h i hi
  · exact h

theorem buckets (h : Related p q) (x : Vector Fr n) (k j : Nat) (le : j ≤ n) :
    Related (placed p x k j) (placed q x k j) := by
  induction j with
  | zero =>
    intro i hi
    simpa [placed,G1Lincomb.empty] using identity
  | succ j ih =>
    have lt : j < n := le
    unfold placed
    rw [foldFirst_step _ _ lt,foldFirst_step _ _ lt]
    exact insert (ih (by omega)) (h j lt) (byte x k ⟨j,lt⟩)

theorem running (h : Related a b) (j : Nat) (le : j ≤ 255) :
    Matches (sweep a j).1 (sweep b j).1 ∧ Matches (sweep a j).2 (sweep b j).2 := by
  induction j with
  | zero => exact ⟨identity,identity⟩
  | succ j ih =>
    have lt : j < 255 := le
    obtain ⟨sum,prev⟩ := ih (by omega)
    have next := prev.add (h (255-j) (by omega))
    unfold sweep
    rw [foldFirst_step _ _ lt,foldFirst_step _ _ lt]
    exact ⟨sum.add next,next⟩

theorem shifted (m : Matches s t) (j : Nat) : Matches (shift s j) (shift t j) := by
  induction j with
  | zero => exact m
  | succ j ih =>
    rw [shift_next,shift_next]
    exact ih.add ih

theorem accumulated (h : Related p q) (x : Vector Fr n) (j : Nat) (le : j ≤ w) :
    Matches (acc p x w j) (acc q x w j) := by
  induction j with
  | zero => exact identity
  | succ j ih =>
    have lt : j < w := le
    rw [acc_step _ _ lt,acc_step _ _ lt]
    apply Matches.add _ (running (buckets h x _ n le_rfl) 255 le_rfl).1
    unfold ready
    split
    · exact identity
    · exact shifted (ih (by omega)) 8

#print axioms identity
#print axioms insert
#print axioms buckets
#print axioms running
#print axioms shifted
#print axioms accumulated
end Crypto.Kzg.VerifyBlobKzgProofBatch.Projective
