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

def Ready (A : Loop n S E) (s : S) (w j : Nat) :=
  ∀ z, A.has s 0 z (ready (A.p z) A.x w j)

def Filled (A : Loop n S E) (s : S) (w t k j : Nat) :=
  A.Ready s w t ∧ (∀ z, A.has s 256 z G1.zero) ∧ (∀ z, A.has s 257 z G1.zero) ∧
    ∀ i (hi : i < 256), 1 ≤ i → ∀ z, A.has s i z (placed (A.p z) A.x k j)[i]

theorem Steps.erase (u : A.Steps) {s : S} {d : Nat} (hk : k < 32)
    (pos : 1 ≤ d) (fit : d < 258) (entry : A.holds s (.clear k d)) :
    ∃ t, A.Route s t (258-d) ∧ A.holds t (.bucket k 0) ∧
      (∀ i, d ≤ i → i < 258 → ∀ z, A.has t i z G1.zero) ∧
      ∀ i, i < d → ∀ z v, A.has s i z v → A.has t i z v := by
  obtain ⟨t,e,h,w⟩ := u.clear hk pos fit entry
  split at h
  · rename_i next
    obtain ⟨v,f,hh,done,left⟩ := u.erase hk (by omega : 1 ≤ d+1) next h
    -- The next erasures only affect strictly larger indices.
    exact ⟨v,(e.join f).weaken (by omega),hh,by
      intro i lo hi z
      by_cases eq : i = d
      · subst i
        exact left d (by omega) z _ (w.1 z)
      exact done i (by omega) hi z,fun i lt z a b => left i (by omega) z a (w.2 i (by omega) (by omega) z a b)⟩
  exact ⟨t,e.weaken (by omega),h,by
    intro i lo hi z
    rw [show i=d by omega]
    exact w.1 z,fun i lt => w.2 i (by omega) (by omega)⟩
termination_by 258-d
decreasing_by omega

theorem Steps.initialize (u : A.Steps) {t : Nat} (hk : k < 32)
    (h : A.holds s (.clear k 1)) (start : A.Ready s w t) :
    ∃ v, A.Route s v 257 ∧ A.holds v (.bucket k 0) ∧ A.Filled v w t k 0 := by
  obtain ⟨v,e,a,b,c⟩ := u.erase hk (by decide : 1 ≤ 1) (by decide) h
  refine ⟨v,e,a,fun z => c 0 (by decide) z _ (start z),b 256 (by decide) (by decide),
    b 257 (by decide) (by decide),?_⟩
  intro i hi lo z
  simpa [placed,empty] using b i lo (by omega) z

theorem placed_next (p : Vector Point n) (x : Vector Fr n) (k : Nat) (i : Fin n) :
    placed p x k (i.val+1) = put (placed p x k i.val) p[i.val] (byte x k i) :=
  foldFirst_step _ _ i.isLt

theorem Steps.insert (u : A.Steps) {t : Nat} (hk : k < 32) (i : Fin n)
    (h : A.holds s (.bucket k i.val)) (start : A.Filled s w t k i.val) :
    ∃ v, A.Route s v 1 ∧ A.holds v (afterBucket n k i.val) ∧ A.Filled v w t k (i.val+1) := by
  obtain ⟨a,b,c,d⟩ := start
  have lt := (byte A.x k i).isLt
  by_cases nz : (byte A.x k i).val ≠ 0
  · obtain ⟨v,e,h',q,y⟩ := u.put i hk nz h _ (d _ lt (by omega))
    refine ⟨v,e,h',fun z => y 0 (by decide) (by omega) z _ (a z),
      fun z => y 256 (by decide) (by omega) z _ (b z),
      fun z => y 257 (by decide) (by omega) z _ (c z),?_⟩
    intro m hm lo z
    rw [placed_next,Crypto.Kzg.G1Lincomb.put,if_pos nz]
    by_cases eq : m = (byte A.x k i).val
    · subst m
      rw [Vector.getElem_set_self]
      exact q z
    rw [Vector.getElem_set_ne (by omega)] <;> try omega
    exact y m (by omega) eq z _ (d m hm lo z)
  obtain ⟨v,e,h',y⟩ := u.skip i hk (not_not.mp nz) h
  refine ⟨v,e,h',fun z => y 0 (by decide) z _ (a z),
    fun z => y 256 (by decide) z _ (b z),
    fun z => y 257 (by decide) z _ (c z),?_⟩
  intro m hm lo z
  rw [placed_next,Crypto.Kzg.G1Lincomb.put,if_neg nz]
  exact y m (by omega) z _ (d m hm lo z)

theorem Steps.fill (u : A.Steps) {s : S} {j t : Nat} (hk : k < 32) (hj : j < n)
    (h : A.holds s (.bucket k j)) (start : A.Filled s w t k j) :
    ∃ v, A.Route s v (n-j) ∧ A.holds v (.running k 255) ∧ A.Filled v w t k n := by
  obtain ⟨v,e,h',done⟩ := u.insert hk ⟨j,hj⟩ h start
  change A.holds v (afterBucket n k j) at h'
  unfold afterBucket at h'
  split at h'
  · rename_i next
    obtain ⟨p,f,a,b⟩ := u.fill hk next h' done
    exact ⟨p,(e.join f).weaken (by omega),a,b⟩
  change A.Filled v w t k (j+1) at done
  rw [show j+1=n by omega] at done
  exact ⟨v,e.weaken (by omega),h',done⟩
termination_by n-j
decreasing_by omega

#print axioms Steps.fill
end Loop
end Crypto.Kzg.G1Lincomb
