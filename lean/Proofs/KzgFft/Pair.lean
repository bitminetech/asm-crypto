import Reference.KzgFft

namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (fftStage stage_pair_lt stage_root_lt)

variable {n h m j : Nat}

/-- Layout of one butterfly. The block number is j / h and the offset is j % h. -/
def low (h j : Nat) := 2 * h * (j / h) + j % h
def high (h j : Nat) := low h j + h
def twiddle (m h j : Nat) := m * (j % h)

theorem high_lt (size : n = m * (2*h)) (hj : j < m*h) : high h j < n := by
  rw [size,high,low,Nat.add_right_comm]
  exact stage_pair_lt hj

theorem low_lt (size : n = m * (2*h)) (hj : j < m*h) : low h j < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (high_lt size hj)

theorem root_lt (size : n = m * (2*h)) (hj : j < m*h) : twiddle m h j < n :=
  size.symm ▸ stage_root_lt hj

theorem width_pos (hj : j < m*h) : 0 < h := by
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at hj

theorem low_coords (hh : 0 < h) (j : Nat) :
    low h j / (2*h) = j/h ∧ low h j % (2*h) = j%h := by
  have sm : j%h < 2*h := (Nat.mod_lt j hh).trans_le (by omega)
  rw [low,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt sm,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  exact ⟨rfl,rfl⟩

theorem high_coords (hh : 0 < h) (j : Nat) :
    high h j / (2*h) = j/h ∧ high h j % (2*h) = j%h+h := by
  have sm : j%h+h < 2*h := by have := Nat.mod_lt j hh;omega
  rw [high,low,Nat.add_assoc,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt sm,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  exact ⟨rfl,rfl⟩

def product (roots x : Vector Fr n) (size : n = m * (2*h)) (hj : j < m*h) : Fr :=
  x[high h j]'(high_lt size hj) * roots[twiddle m h j]'(root_lt size hj)

theorem fst_eq (roots x : Vector Fr n) (size : n = m * (2*h)) (hj : j < m*h) :
    (fftStage roots x m h size)[low h j]'(low_lt size hj) =
      x[low h j]'(low_lt size hj) + product roots x size hj := by
  have hh := width_pos hj
  obtain ⟨q,r⟩ := low_coords hh j
  have little : low h j % (2*h) < h := r ▸ Nat.mod_lt _ hh
  have index : h * (low h j / (2*h)) + low h j % (2*h) = j := by
    rw [q,r,Nat.div_add_mod]
  simp only [fftStage,Vector.getElem_ofFn,dif_pos little,index]
  simp only [product,twiddle,high,low,Nat.add_right_comm (2*h*(j/h)) (j%h) h]
  rfl

theorem snd_eq (roots x : Vector Fr n) (size : n = m * (2*h)) (hj : j < m*h) :
    (fftStage roots x m h size)[high h j]'(high_lt size hj) =
      x[low h j]'(low_lt size hj) - product roots x size hj := by
  have hh := width_pos hj
  obtain ⟨q,r⟩ := high_coords hh j
  have large : ¬ high h j % (2*h) < h := by omega
  have index : h * (high h j / (2*h)) + (high h j % (2*h) - h) = j := by
    rw [q,r,Nat.add_sub_cancel,Nat.div_add_mod]
  simp only [fftStage,Vector.getElem_ofFn,dif_neg large,index,show high h j - h = low h j from Nat.add_sub_cancel _ _]
  simp only [product,twiddle,high,low,Nat.add_right_comm (2*h*(j/h)) (j%h) h]

end Crypto.Kzg.Fft
