namespace Crypto.Secp256k1.Sign

/-- A finite family of instruction budgets has a uniform upper bound. -/
theorem uniform_cost (n : Nat) (p : Nat → Nat → Prop)
    (bound : ∀ i, i < n → ∃ b, ∀ k, p i k → k ≤ b) :
    ∃ b, ∀ i, i < n → ∀ k, p i k → k ≤ b := by
  induction n with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨b,small⟩ := ih (fun i hi => bound i (by omega))
    obtain ⟨c,last⟩ := bound n (by omega)
    refine ⟨max b c,?_⟩
    intro i hi k h
    by_cases e : i = n
    · exact Nat.le_trans (last k (e ▸ h)) (Nat.le_max_right _ _)
    · exact Nat.le_trans (small i (by omega) k h) (Nat.le_max_left _ _)

/-- The only public inputs to a nested MAC trace that vary at a fixed load
    address are its call site, stack address and bounded message length. -/
theorem mac_uniform_cost (sites : Nat) (p : Nat → Nat → Nat → Nat → Prop)
    (unique : ∀ i addr n k l, p i addr n k → p i addr n l → k = l) :
    ∃ b, ∀ i, i < sites → ∀ addr, addr < 2^64 → ∀ n, n < 98 → ∀ k, p i addr n k → k ≤ b := by
  classical
  let q i addr k := ∃ n, n < 98 ∧ p i addr n k
  let r i k := ∃ addr, addr < 2^64 ∧ q i addr k
  have one (i addr n : Nat) (_ : n < 98) : ∃ b, ∀ k, p i addr n k → k ≤ b := by
    by_cases hit : ∃ k, p i addr n k
    · obtain ⟨k,h⟩ := hit
      exact ⟨k,fun l g => Nat.le_of_eq (unique _ _ _ _ _ g h)⟩
    · exact ⟨0,fun k h => False.elim (hit ⟨k,h⟩)⟩
  have two (i addr : Nat) (_ : addr < 2^64) : ∃ b, ∀ k, q i addr k → k ≤ b := by
    obtain ⟨b,h⟩ := uniform_cost 98 _ (one i addr)
    exact ⟨b,fun k ⟨n,hn,g⟩ => h n hn k g⟩
  have three (i : Nat) (_ : i < sites) : ∃ b, ∀ k, r i k → k ≤ b := by
    obtain ⟨b,h⟩ := uniform_cost (2^64) _ (two i)
    exact ⟨b,fun k ⟨addr,ha,g⟩ => h addr ha k g⟩
  obtain ⟨b,h⟩ := uniform_cost sites _ three
  exact ⟨b,fun i hi addr ha n hn k g => h i hi k ⟨addr,ha,n,hn,g⟩⟩

end Crypto.Secp256k1.Sign
