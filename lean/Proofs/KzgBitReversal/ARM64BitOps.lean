import Proofs.ARM64.ImportedArithmetic

/-!
The scalar CLZ and RBIT bridges adapt two lemmas from the pinned ARM64 model's
ProofLib.Lemmas. The native verifier builds the ISA model without ProofLib.
-/
namespace Crypto.KzgBitReversal.ARM64

theorem countLeadingZeros_loop_eq_clzAuxRec {w : Nat} (x : BitVec w) :
    ∀ k : Nat, BitVec.ofNat w (Arm64.countLeadingZeros.loop x (k + 1)) = x.clzAuxRec k
  | 0 => by
    rw [Arm64.countLeadingZeros.loop, BitVec.clzAuxRec_zero]
    split <;> rfl
  | k + 1 => by
    rw [Arm64.countLeadingZeros.loop, BitVec.clzAuxRec_succ]
    split
    · rfl
    · exact countLeadingZeros_loop_eq_clzAuxRec x k


theorem ofNat_countLeadingZeros64 (x : BitVec 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros x) = x.clz :=
  countLeadingZeros_loop_eq_clzAuxRec x 63

set_option linter.unusedSimpArgs false in
private theorem reverseBits_foldl_getLsbD (x : BitVec 64) (l : List Nat) (acc : BitVec 64)
    (hl : ∀ i ∈ l, i < 64) (j : Nat) (hj : j < 64) :
    (l.foldl (fun s i => if x.getLsbD i = true then s ||| 1#64 <<< (64 - 1 - i) else s) acc).getLsbD j
      = (acc.getLsbD j || l.any (fun i => x.getLsbD i && (63 - i == j))) := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    have hi : i < 64 := hl i (by simp)
    rw [List.foldl_cons, ih _ (fun a ha => hl a (by simp [ha]))]
    simp only [List.any_cons]
    by_cases hx : x.getLsbD i = true
    · simp only [hx, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Bool.true_and]
      by_cases hij : 63 - i = j
      · subst hij
        simp
        omega
      · have : (63 - i == j) = false := by simpa using hij
        simp only [this]
        have h0 : (decide (j < 64) && !decide (j < 63 - i) && decide (j - (63 - i) = 0)) = false := by
          cases h1 : decide (j < 63 - i) <;> simp_all <;> omega
        simp [BitVec.getLsbD_one, h0]
    · simp only [hx, Bool.false_and, Bool.false_or]
      simp


theorem reverseBits_eq_reverse (x : BitVec 64) :
    Arm64.reverseBits x = x.reverse := by
  simp only [Arm64.reverseBits, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have h : ∀ i (s : BitVec 64),
      (if x.getLsbD i = true then (pure (ForInStep.yield (s ||| 1#64 <<< (64 - 1 - i))) : Id _)
        else pure (ForInStep.yield s)) =
      pure (ForInStep.yield (if x.getLsbD i = true then s ||| 1#64 <<< (64 - 1 - i) else s)) := by
    intro i s; split <;> rfl
  simp only [pure_bind, h, List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [reverseBits_foldl_getLsbD x _ _ (by intro i hi; simp [List.mem_range'] at hi; omega) j hj]
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  have h0 : BitVec.getLsbD (0 : BitVec 64) j = false := by simp
  rw [h0, Bool.false_or]
  simp only [hj, decide_true, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range', Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, ⟨k, hk, rfl⟩, h1, h2⟩
    have : 64 - 1 - j = 0 + 1 * k := by omega
    rw [this]; exact h1
  · intro h1
    exact ⟨64 - 1 - j, ⟨64 - 1 - j, by omega, by omega⟩, h1, by omega⟩

end Crypto.KzgBitReversal.ARM64
