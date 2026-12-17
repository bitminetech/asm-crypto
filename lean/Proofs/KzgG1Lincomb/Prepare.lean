import Proofs.KzgG1Lincomb.Loop

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}
namespace Loop
variable {S E : Type} {A : Loop n S E} {s : S} {k j : Nat}

def Zero (A : Loop n S E) (s : S) := ∀ b, A.has s 0 b G1.zero

theorem Prepare.convert_all (u : A.Prepare) {s : S} {j : Nat} (hj : j < n)
    (entry : A.holds s (.convert j)) (zero : A.Zero s) :
    ∃ t, A.Route s t (n-j) ∧ A.holds t (.scan 31 0) ∧ A.Zero t := by
  obtain ⟨t,e,h,w⟩ := u.convert hj entry
  have z : A.Zero t := fun b => w 0 (by decide) b _ (zero b)
  split at h
  · rename_i h'
    obtain ⟨v,f,a,b⟩ := u.convert_all h' h z
    exact ⟨v,(e.join f).weaken (by omega),a,b⟩
  exact ⟨t,e.weaken (by omega),h,z⟩
termination_by n-j
decreasing_by omega

def first (x : Vector Fr n) := if windows x = 0 then Phase.done else .clear (windows x-1) 1

theorem Prepare.scan_all (u : A.Prepare) {s : S} {j k : Nat} (hj : j < n) (hk : k < 32)
    (bound : windows A.x ≤ k+1)
    (seen : ∀ i : Fin n, i.val < j → (byte A.x k i).val = 0)
    (entry : A.holds s (.scan k j)) (zero : A.Zero s) :
    ∃ t, A.Route s t (k*n+(n-j)) ∧ A.holds t (first A.x) ∧ A.Zero t := by
  let i : Fin n := ⟨j,hj⟩
  obtain ⟨t,e,h,w⟩ := u.scan i hk entry
  have z : A.Zero t := fun b => w 0 (by decide) b _ (zero b)
  have digit := leading A.x k bound
  by_cases nz : (byte A.x k i).val ≠ 0
  · have large : ¬windows A.x ≤ k := fun le => nz (digit.mp le i)
    have eq : first A.x = .clear k 1 := by
      rw [first,if_neg (by omega),show windows A.x-1=k by omega]
    rw [if_pos nz] at h
    exact ⟨t,e.weaken (by omega),eq.symm ▸ h,z⟩
  rw [if_neg nz] at h
  have more : ∀ v : Fin n, v.val < j+1 → (byte A.x k v).val = 0 := by
    intro v hv
    by_cases lt : v.val < j
    · exact seen v lt
    rw [show v=i by apply Fin.ext;change v.val = j;omega]
    exact not_not.mp nz
  by_cases next : j+1 < n
  · rw [if_pos next] at h
    obtain ⟨v,f,a,b⟩ := u.scan_all next hk bound more h z
    exact ⟨v,(e.join f).weaken (by omega),a,b⟩
  rw [if_neg next] at h
  have small : windows A.x ≤ k := digit.mpr fun v => more v (by omega)
  cases k with
  | zero =>
    rw [first,if_pos (by omega)]
    exact ⟨t,e.weaken (by omega),h,z⟩
  | succ k =>
    have init : A.holds t (.scan k 0) := h
    obtain ⟨v,f,a,b⟩ := u.scan_all (Nat.zero_lt_of_lt hj) (by omega) small
      (by intro v hv;omega) init z
    exact ⟨v,(e.join f).weaken (by rw [Nat.succ_mul];omega),a,b⟩
termination_by (k,n-j)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem Prepare.run (u : A.Prepare) (entry : A.holds s .start) :
    ∃ t, A.Route s t (1+33*n) ∧ A.holds t (first A.x) ∧ A.Zero t := by
  obtain ⟨t,e,h,w⟩ := u.init entry
  by_cases empty : n = 0
  · have none : windows A.x ≤ 0 := (windows_le A.x 0).mpr (by intro i;have := i.isLt;omega)
    rw [if_pos empty] at h
    rw [first,if_pos (by omega)]
    exact ⟨t,e.weaken (by omega),h,w.1⟩
  rw [if_neg empty] at h
  obtain ⟨v,f,a,b⟩ := u.convert_all (by omega : 0 < n) h w.1
  obtain ⟨y,g,c,d⟩ := u.scan_all (by omega : 0 < n) (by decide : 31 < 32)
    (windows_bound A.x) (by intro i hi;omega) a b
  exact ⟨y,((e.join f).join g).weaken (by omega),c,d⟩

#print axioms Prepare.run
end Loop
end Crypto.Kzg.G1Lincomb
