import Proofs.KzgG1Lincomb.Buckets

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}
namespace Loop
variable {S E : Type} {A : Loop n S E} {s : S} {k j : Nat}

def sums (A : Loop n S E) (k i : Nat) (b : Bool) :=
  sweep (placed (A.p b) A.x k n) i

def Summed (A : Loop n S E) (s : S) (w t k i : Nat) :=
  A.Ready s w t ∧ (∀ z, A.has s 256 z (A.sums k i z).2) ∧
    (∀ z, A.has s 257 z (A.sums k i z).1) ∧
    ∀ d (hd : d < 256), 1 ≤ d → ∀ z, A.has s d z (placed (A.p z) A.x k n)[d]

theorem sums_next (A : Loop n S E) (k i : Nat) (h : i < 255) (z : Bool) :
    A.sums k (i+1) z =
      let running := G1.add (A.sums k i z).2 (placed (A.p z) A.x k n)[255-i]
      ⟨G1.add (A.sums k i z).1 running, running⟩ := by
  unfold sums sweep
  rw [foldFirst_step _ _ h]

theorem Steps.pair (u : A.Steps) {t : Nat} (hk : k < 32) (hj : j < 255)
    (h : A.holds s (.running k (255-j))) (start : A.Summed s w t k j) :
    ∃ v, A.Route s v 2 ∧ A.holds v (afterPartial k (255-j)) ∧ A.Summed v w t k (j+1) := by
  obtain ⟨a,b,c,d⟩ := start
  obtain ⟨v,e,entry,sum,preserve⟩ := u.running hk (by omega : 1 ≤ 255-j) (by omega) h _ _ b
    (d _ (by omega) (by omega))
  obtain ⟨y,f,h',total,keep⟩ := u.accumulate hk (by omega) (by omega) entry _ _
    (fun z => preserve 257 (by decide) (by decide) z _ (c z)) sum
  refine ⟨y,e.join f,h',?_,?_,?_,?_⟩
  · intro z
    exact keep 0 (by decide) (by decide) z _ (preserve 0 (by decide) (by decide) z _ (a z))
  · intro z
    rw [sums_next _ _ _ hj]
    exact keep 256 (by decide) (by decide) z _ (sum z)
  · intro z
    rw [sums_next _ _ _ hj]
    exact total z
  intro i hi lo z
  exact keep i (by omega) (by omega) z _ (preserve i (by omega) (by omega) z _ (d i hi lo z))

theorem Steps.sweep_all (u : A.Steps) {s : S} {j t : Nat} (hk : k < 32) (hj : j < 255)
    (h : A.holds s (.running k (255-j))) (start : A.Summed s w t k j) :
    ∃ v, A.Route s v (2*(255-j)) ∧ A.holds v (.combine k) ∧ A.Summed v w t k 255 := by
  obtain ⟨v,e,h',done⟩ := u.pair hk hj h start
  unfold afterPartial at h'
  split at h'
  · rw [show j+1=255 by omega] at done
    exact ⟨v,e.weaken (by omega),h',done⟩
  rw [show 255-j-1=255-(j+1) by omega] at h'
  obtain ⟨p,f,a,b⟩ := u.sweep_all hk (by omega : j+1 < 255) h' done
  exact ⟨p,(e.join f).weaken (by omega),a,b⟩
termination_by 255-j
decreasing_by omega

theorem Steps.single (u : A.Steps) (positive : 0 < n) (size : w ≤ 32) (hj : j < w)
    (h : A.holds s (.clear (w-1-j) 1)) (start : A.Ready s w j) :
    ∃ v, A.Route s v (n+768) ∧ A.holds v (afterCombine (w-1-j)) ∧
      ∀ z, A.has v 0 z (acc (A.p z) A.x w (j+1)) := by
  have hk : w-1-j < 32 := by omega
  obtain ⟨a,e,aa,ab⟩ := u.initialize hk h start
  obtain ⟨b,f,ba,bb⟩ := u.fill hk positive aa ab
  obtain ⟨c,g,ca,cb⟩ := u.sweep_all hk (by decide : 0 < 255) ba (show A.Summed b w j (w-1-j) 0 from bb)
  obtain ⟨v,r,va,vb⟩ := u.combine hk ca _ _ cb.1 cb.2.2.1
  refine ⟨v,(((e.join f).join g).join r).weaken (by omega),va,?_⟩
  intro z
  rw [acc_step _ _ hj]
  exact vb.1 z

#print axioms Steps.single
end Loop
end Crypto.Kzg.G1Lincomb
