import Proofs.BlsFpSqrt.X86StandardPowerRights

namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def powerInvocation {fast : Bool} {base : Val} (c : Invocation fast base)
    (powLoaded : Crypto.X86_64.FieldReplay.loaded (Crypto.BlsFpPow.X86_64.Standard.instructions fast) (powerAt fast base) (powerEntry c))
    (mulLoaded : if fast then Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt fast base) (powerEntry c) else Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt fast base) (powerEntry c)) :
    Crypto.BlsFpPow.X86_64.Standard.Invocation fast (powerAt fast base) := by
  let cpu := powerEntry c
  have matchPool : Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powerAt fast base) = poolArea fast base := rfl
  have validResult : (Crypto.BlsFpPow.X86_64.Standard.outputArea cpu).Valid := by
    rw [power_output c]
    exact regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide)
  have sep (k : Region) (kept : ∀ p, k.Contains p → (exponentArea base).Contains p ∨
      (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p) :
      (Crypto.BlsFpPow.X86_64.Standard.outputArea cpu).Disjoint k ∧
        (Crypto.BlsFpPow.X86_64.Standard.frame cpu).Disjoint k :=
    ⟨fun p h => constants_disjoint c p (child_result_allowed c p h.1) (kept p h.2),
      fun p h => constants_disjoint c p (child_frame_allowed c p h.1) (kept p h.2)⟩
  have exp := sep (Crypto.BlsFpPow.X86_64.Standard.exponentArea cpu) (fun p h => .inl (power_exponent c ▸ h))
  have one := sep (oneArea fast base) (fun p h => .inr (.inl h))
  have pool := sep (Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powerAt fast base)) (fun p h => .inr (.inr (matchPool ▸ h)))
  have poolSize : (poolArea fast base).bytes = 56 := by cases fast <;> rfl
  have productLoaded : if fast then Crypto.BlsFpMul.X86_64.ADX.loaded (Crypto.BlsFpPow.X86_64.Standard.calleeBase true (powerAt fast base)) cpu else Crypto.BlsFpMul.X86_64.StandardCall.loaded (Crypto.BlsFpPow.X86_64.Standard.calleeBase false (powerAt fast base)) cpu := by
    cases fast <;> simpa only [Bool.false_eq_true, if_false, if_true, product_base] using mulLoaded
  have canonical := c.inputReduced
  refine {
    cpu := cpu
    authority := powerAuthority c
    pc := rfl
    active := (prepare c.cpu c.active).live
    image := powLoaded
    multiply := productLoaded
    wrapperExtent := c.codeValid .power
    productExtent := ?_
    wrapperRights := child_wrap_right c
    productRights := ?_
    calleeTarget := product_base fast base ▸ c.canonicalMultiply
    returnTarget := power_return c ▸ c.canonicalAfterPow
    stackAvailable := ?_
    stackAligned := return_aligned c
    stackRead := ?_
    stackWrite := ?_
    input := input_child c
    exponent := exp_readable c
    savedReturn := ret_readable c
    one := one_readable c
    constants := pool_readable c
    outputExtent := validResult
    outputWrite := ?_
    outputInput := ?_
    stackInput := ?_
    stackOutput := ?_
    stackExponent := exp.2
    stackReturn := ?_
    stackOne := one.2
    stackPool := pool.2
    outputExponent := exp.1
    outputReturn := ?_
    outputPool := pool.1
    outputOne := one.1
    inputAligned := power_input c ▸ c.inputAligned
    outputAligned := ?_
    exponentAligned := power_exponent c ▸ c.exponentAligned
    poolAligned := matchPool ▸ c.poolAligned
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    canonicalInput := ?_
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩ }
  · rw [product_area]
    exact c.codeValid .multiply
  · cases fast <;> simpa [imageInstructions, product_base] using child_mul_right c
  · rw [(power_registers c).2.2.2.1]
    have fits := c.stackAvailable
    rw [BitVec.toNat_sub]
    change 936 ≤ (2 ^ 64 - 160 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64
    omega
  · intro p h
    obtain ⟨valid, reads⟩ := c.stackRead p (child_frame_allowed c p h)
    exact ⟨valid, reads, .inr (.inl h)⟩
  · intro p h
    obtain ⟨valid, writes⟩ := c.stackWrite p (child_frame_allowed c p h)
    exact ⟨valid, writes, .inl h⟩
  · intro p h
    obtain ⟨valid, writes⟩ := c.stackWrite p (child_result_allowed c p h)
    exact ⟨valid, writes, .inr h⟩
  · rw [power_input]
    exact fun p h => c.stackInput p ⟨child_result_allowed c p h.1, h.2⟩
  · rw [power_input]
    exact fun p h => c.stackInput p ⟨child_frame_allowed c p h.1, h.2⟩
  · rw [power_frame, power_output]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 944 + 48 ≤ 1096; decide)
  · rw [power_frame, power_slot]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 936 + 8 ≤ 1096; decide)
  · rw [power_output, power_slot]
    have disjoint := regionSlices_disjoint (frame c.cpu) 936 8 944 48 c.frame_valid
      (by decide) (by change 944 + 48 ≤ 1096; decide)
    exact fun p h => disjoint p ⟨h.2, h.1⟩
  · rw [power_output, candidate_address, BitVec.toNat_sub]
    have aligned := c.stackAligned
    have fits := c.stackAvailable
    change ((2 ^ 64 - 152 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 8 = 0
    omega
  · change (readLimbs cpu.mem (oneArea fast base).base).value = _
    rw [limbs_kept _ _ _ c.montgomeryOne.extent (by change 48 ≤ 48; decide) (fun p hit => constants_stable c p (.inr (.inl hit)))]
    exact c.oneMatch
  · have same := limbs_kept c.cpu.mem cpu.mem (poolArea fast base) c.constants.extent
        (by simp [poolSize]) (fun p hit => constants_stable c p (.inr (.inr hit)))
    cases fast with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [product_base]
      rw [standard_modulus_limbs, standard_pool, same]
      have h := c.poolMatch
      simp only [Bool.false_eq_true, if_false] at h
      rw [standard_modulus_limbs, standard_pool] at h
      exact h
    | true =>
      simp only [if_true]
      rw [product_base]
      rw [adx_modulus_limbs, adx_pool, same]
      have h := c.poolMatch
      simp only [if_true] at h
      rw [adx_modulus_limbs, adx_pool] at h
      exact h
  · have same := read_word_of_agreement c.cpu.mem cpu.mem (poolArea fast base) c.constants.extent
        (fun p hit => constants_stable c p (.inr (.inr hit))) 48 (by simp [poolSize])
    cases fast with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [product_base]
      have h := c.inverseMatch
      simp only [Bool.false_eq_true, if_false] at h
      rw [standard_inverse_address, standard_pool, same]
      rw [standard_inverse_address, standard_pool] at h
      exact h
    | true =>
      simp only [if_true]
      rw [product_base]
      have h := c.inverseMatch
      simp only [if_true] at h
      rw [adx_inverse_address, adx_pool, same]
      rw [adx_inverse_address, adx_pool] at h
      exact h
  · rw [power_input, power_input_value]
    exact canonical


theorem image_kept {fast : Bool} {base : Val} (c : Invocation fast base) (i : Image) :
    Crypto.X86_64.FieldReplay.loaded (imageInstructions fast i) (imageBase fast base i) (powerEntry c) := by
  intro offset fits
  have member := Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid i) offset fits
  have outside : ¬ (frame c.cpu).Contains (imageBase fast base i + BitVec.ofNat 64 offset) := by
    intro stack
    exact c.exclusiveShared _ (.inl stack) (.inl ⟨i, member⟩)
  change UInt8.ofBitVec ((powerEntry c).mem.read (imageBase fast base i + BitVec.ofNat 64 offset)) = _
  rw [power_keeps_outside c _ outside]
  exact c.loaded i offset fits

def checkedPowerInvocation {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.Invocation fast (powerAt fast base) :=
  powerInvocation c (image_kept c .power) (by
    cases fast <;> simpa [imageInstructions, imageBase, Crypto.X86_64.FieldReplay.loaded,
      Crypto.BlsFpMul.X86_64.StandardCall.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded]
      using image_kept c .multiply)

end Crypto.BlsFpSqrt.X86_64.Standard
