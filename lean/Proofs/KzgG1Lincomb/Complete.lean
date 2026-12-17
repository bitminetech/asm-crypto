import Proofs.KzgG1Lincomb.Sweep
import Proofs.KzgG1Lincomb.Prepare

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}
namespace Loop
variable {S E : Type} {A : Loop n S E} {s : S} {k j : Nat}

theorem Steps.double_all (u : A.Steps) {s : S} {i : Nat} (hk : k+1 < 32) (hi : i < 8)
    (h : A.holds s (.twice k (8-i))) (v : Bool → Point)
    (start : ∀ b, A.has s 0 b (shift (v b) i)) :
    ∃ y, A.Route s y (8-i) ∧ A.holds y (.clear k 1) ∧
      ∀ b, A.has y 0 b (shift (v b) 8) := by
  obtain ⟨t,e,q,out⟩ := u.twice hk (by omega : 1 ≤ 8-i) (by omega) h _ start
  have new (b : Bool) : A.has t 0 b (shift (v b) (i+1)) := by
    rw [shift_next]
    exact out.1 b
  split at q
  · rw [show i+1=8 by omega] at new
    exact ⟨t,e.weaken (by omega),q,new⟩
  rw [show 8-i-1=8-(i+1) by omega] at q
  obtain ⟨y,f,a,b⟩ := u.double_all hk (by omega : i+1 < 8) q v new
  exact ⟨y,(e.join f).weaken (by omega),a,b⟩
termination_by 8-i
decreasing_by omega

theorem Steps.all_windows (u : A.Steps) {s : S} {j : Nat} (positive : 0 < n)
    (size : w ≤ 32) (hj : j < w)
    (h : A.holds s (.clear (w-1-j) 1)) (start : A.Ready s w j) :
    ∃ v, A.Route s v ((w-j)*(n+776)) ∧ A.holds v .done ∧
      ∀ z, A.has v 0 z (acc (A.p z) A.x w w) := by
  obtain ⟨v,e,a,b⟩ := u.single positive size hj h start
  have factor : (w-j)*(n+776) = (n+776) + (w-(j+1))*(n+776) := by
    conv => lhs; rw [show w-j=1+(w-(j+1)) by omega,Nat.add_mul,Nat.one_mul]
  unfold afterCombine at a
  split at a
  · rw [show j+1=w by omega] at b
    exact ⟨v,e.weaken (by omega),a,b⟩
  obtain ⟨y,f,c,d⟩ := u.double_all (by omega : (w-1-j-1)+1 < 32) (by decide : 0 < 8) a
    (fun z => acc (A.p z) A.x w (j+1)) b
  rw [show w-1-j-1=w-1-(j+1) by omega] at c
  obtain ⟨t,g,r,result⟩ := u.all_windows positive size (by omega : j+1 < w) c
    (by intro z;rw [ready_next];exact d z)
  exact ⟨t,((e.join f).join g).weaken (by omega),r,result⟩
termination_by w-j
decreasing_by omega

def budget (n : Nat) := 1 + 33*n + 32*(n+776)

theorem execute (p : A.Prepare) (u : A.Steps) (entry : A.holds s .start) :
    ∃ t, A.Route s t (budget n) ∧ A.holds t .done ∧
      ∀ z, A.has t 0 z (acc (A.p z) A.x (windows A.x) (windows A.x)) := by
  obtain ⟨v,e,a,b⟩ := p.run entry
  unfold first at a
  split at a
  · rename_i zero
    rw [zero]
    exact ⟨v,e.weaken (by unfold budget;omega),a,b⟩
  have pos : 0 < n := by
    by_contra small
    have : windows A.x ≤ 0 := (windows_le A.x 0).mpr (by intro i;have := i.isLt;omega)
    omega
  obtain ⟨t,f,r,result⟩ := u.all_windows pos (windows_bound A.x)
    (by omega : 0 < windows A.x) a b
  exact ⟨t,(e.join f).weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ (windows_bound A.x)) _),r,result⟩

#print axioms execute
end Loop
end Crypto.Kzg.G1Lincomb
