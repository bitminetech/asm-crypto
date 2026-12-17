import Proofs.KzgG1Lincomb.Window
import Proofs.KzgFrInverse.Scalar

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}

private def measure (v : Vector Nat n) (m : Nat) (i : Fin n) :=
  if v[i.val] ≠ 0 then
    if v[i.val].log2 + 1 > m then v[i.val].log2 + 1 else m
  else m

private theorem smaller (v : Vector Nat n) (m b : Nat) (i : Fin n) :
    measure v m i ≤ b ↔ m ≤ b ∧ v[i.val] < 2^b := by
  unfold measure
  by_cases nz : v[i.val] = 0
  · simp [nz, Nat.two_pow_pos]
  rw [if_pos nz, ← Nat.log2_lt nz]
  split <;> omega

private theorem measure_bound (v : Vector Nat n) (l : List (Fin n)) (m b : Nat) :
    l.foldl (measure v) m ≤ b ↔ m ≤ b ∧ ∀ i ∈ l, v[i.val] < 2^b := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons,ih,smaller]
    simp only [List.forall_mem_cons,and_assoc]

theorem windows_le (x : Vector Fr n) (k : Nat) :
    windows x ≤ k ↔ ∀ i : Fin n, x[i.val].val < 2^(k*8) := by
  have reduce : windows x ≤ k ↔ G1.msmMaxBits (values x) ≤ k*8 := by
    unfold windows
    omega
  rw [reduce]
  change (List.finRange n).foldl (measure (values x)) 0 ≤ k*8 ↔ _
  rw [measure_bound]
  simp [values]

theorem windows_bound (x : Vector Fr n) : windows x ≤ 32 := by
  apply (windows_le x 32).mpr
  intro i
  exact Nat.lt_trans (Fr.val_lt _) (by decide : Fr.modulus < 2^256)

theorem digit (s k : Nat) : G1.windowVal s k = s / 2^(k*8) % 256 := by
  unfold G1.windowVal
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]

theorem digit_zero (s k : Nat) (fit : s < 2^((k+1)*8)) :
    G1.windowVal s k = 0 ↔ s < 2^(k*8) := by
  rw [digit]
  rw [Nat.add_mul,Nat.one_mul,pow_add] at fit
  have small : s / 2^(k*8) < 256 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm];exact fit)
  rw [Nat.mod_eq_of_lt small,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

theorem leading (x : Vector Fr n) (k : Nat) (fit : windows x ≤ k+1) :
    windows x ≤ k ↔ ∀ i : Fin n, G1.windowVal x[i.val].val k = 0 := by
  rw [windows_le]
  exact forall_congr' fun i => (digit_zero _ _ ((windows_le x _).mp fit i)).symm

#print axioms leading
end Crypto.Kzg.G1Lincomb
