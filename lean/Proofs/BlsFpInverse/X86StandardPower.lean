import Proofs.BlsFpSqrt.X86StandardPowerRights
import Proofs.BlsFpInverse.X86StandardPowerMemory
import Proofs.BlsFpPow.X86StandardEqual
import Proofs.BlsFpPow.X86ADXEqual

namespace Crypto.BlsFpInverse.X86_64.Standard

set_option maxRecDepth 16000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)
open Crypto.BlsFpSqrt.X86_64.Standard
  (standard_modulus_limbs adx_modulus_limbs
   standard_inverse_address adx_inverse_address)

private theorem child_frame_allowed {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (Crypto.BlsFpPow.X86_64.Standard.frame (powerEntry fast base c.cpu)).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 0 + 936 ≤ 1000; decide) p (power_frame c ▸ h)

private theorem child_result_allowed {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry fast base c.cpu)).Contains p) : (outputArea c.cpu).Contains p :=
  power_output c ▸ h

private theorem child_wrap_right {fast : Bool} {base : Val} (c : Invocation fast base) :
    CodeAuthority (Crypto.BlsFpPow.X86_64.Standard.instructions fast) (powAt fast base) (powerAuthority c) := by
  refine ⟨?_, fun p own => (c.codeRights .power).separate p own.1 ∘ And.left⟩
  intro i h
  obtain ⟨valid, exec⟩ := (c.codeRights .power).code i h
  exact ⟨valid, exec, .inl (.inl (caller_region_contains_offset _ (c.codeValid .power) i h))⟩

private theorem child_mul_right {fast : Bool} {base : Val} (c : Invocation fast base) :
    CodeAuthority (imageInstructions fast .multiply) (multiplyAt fast base) (powerAuthority c) := by
  refine ⟨?_, fun p own => (c.codeRights .multiply).separate p own.1 ∘ And.left⟩
  intro i h
  obtain ⟨valid, exec⟩ := (c.codeRights .multiply).code i h
  refine ⟨valid, exec, .inl (.inr (.inl ?_))⟩
  have member := caller_region_contains_offset _ (c.codeValid .multiply) i h
  cases fast <;> exact member

private theorem input_child {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry fast base c.cpu)) (powerAuthority c) := by
  rw [power_input c]
  refine ⟨c.input.extent, ?_⟩
  intro p inInput
  obtain ⟨valid, readable⟩ := c.input.read p inInput
  refine ⟨valid, readable, .inl (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))⟩
  rw [power_input c]
  exact ⟨inInput, fun result => c.disjoint p ⟨child_result_allowed c p result, inInput⟩⟩

private theorem constants_disjoint {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (owns : (scope fast base c.cpu).exclusive p)
    (pool : (exponentArea base).Contains p ∨ (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p) : False := by
  exact c.exclusiveShared p owns (.inr (pool.elim Or.inl (fun h => .inr (h.elim Or.inl (fun h => .inr (.inl h))))))

private theorem constants_stable {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (pool : (exponentArea base).Contains p ∨ (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p) :
    (powerEntry fast base c.cpu).mem.read p = c.cpu.mem.read p :=
  power_keeps_outside c p (fun owns => constants_disjoint c p (.inl owns) pool)

private theorem return_aligned {fast : Bool} {base : Val} (c : Invocation fast base) :
    ((powerEntry fast base c.cpu).regs.get .rsp).toNat % 16 = 8 := by
  have avail := c.stackAvailable
  have aligned := c.stackAligned
  rw [power_stack c, BitVec.toNat_sub]
  change ((2 ^ 64 - 64 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 16 = 8
  omega

private theorem ret_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.returnArea (powerEntry fast base c.cpu)) (powerAuthority c) := by
  refine ⟨power_slot c ▸ inner_valid c, ?_⟩
  intro p inLink
  have inParent := inner_in_frame c (power_slot c ▸ inLink)
  obtain ⟨valid, reads⟩ := c.stackRead p inParent
  exact ⟨valid, reads, .inl (.inr (.inr (.inr (.inr (.inr (.inl inLink))))))⟩

private theorem exp_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry fast base c.cpu)) (powerAuthority c) := by
  refine ⟨power_exponent c ▸ c.literal.extent, ?_⟩
  intro p inside
  obtain ⟨valid, reads⟩ := c.literal.read p (power_exponent c ▸ inside)
  exact ⟨valid, reads, .inl (.inr (.inr (.inr (.inr (.inl inside)))))⟩

private theorem one_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (oneArea fast base) (powerAuthority c) := by
  refine ⟨c.montgomeryOne.extent, ?_⟩
  intro p inside
  obtain ⟨valid, reads⟩ := c.montgomeryOne.read p inside
  exact ⟨valid, reads, .inl (.inr (.inr (.inr (.inl inside))))⟩

private theorem pool_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powAt fast base)) (powerAuthority c) := by
  have pool : Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powAt fast base) = poolArea fast base := by
    rfl
  refine ⟨pool ▸ c.constants.extent, ?_⟩
  intro p inside
  obtain ⟨valid, reads⟩ := c.constants.read p (pool ▸ inside)
  exact ⟨valid, reads, .inl (.inr (.inr (.inl inside)))⟩

set_option maxHeartbeats 3000000 in
def powerInvocation {fast : Bool} {base : Val} (c : Invocation fast base) {events : List Event}
    (front : WrapperReplay fast base c.authority c.cpu events (powerEntry fast base c.cpu)) :
    Crypto.BlsFpPow.X86_64.Standard.Invocation fast (powAt fast base) := by
  let cpu := powerEntry fast base c.cpu
  have matchPool : Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powAt fast base) = poolArea fast base := by
    rfl
  have validResult : (Crypto.BlsFpPow.X86_64.Standard.outputArea cpu).Valid := by
    rw [power_output c]
    exact c.outputValid
  have sep (k : Region) (kept : ∀ p, k.Contains p → (exponentArea base).Contains p ∨
      (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p) :
      (Crypto.BlsFpPow.X86_64.Standard.outputArea cpu).Disjoint k ∧
        (Crypto.BlsFpPow.X86_64.Standard.frame cpu).Disjoint k :=
    ⟨fun p h => constants_disjoint c p (.inr (child_result_allowed c p h.1)) (kept p h.2),
      fun p h => constants_disjoint c p (.inl (child_frame_allowed c p h.1)) (kept p h.2)⟩
  have exp := sep (Crypto.BlsFpPow.X86_64.Standard.exponentArea cpu) (fun p h => .inl (power_exponent c ▸ h))
  have one := sep (oneArea fast base) (fun p h => .inr (.inl h))
  have pool := sep (Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powAt fast base)) (fun p h => .inr (.inr (matchPool ▸ h)))
  have canonical := c.inputReduced
  refine {
    cpu := cpu
    authority := powerAuthority c
    pc := rfl
    active := (prepare c.cpu c.active).live
    image := front.keeps_code (c.codeRights .power) (c.loaded .power)
    multiply := ?_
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
  · cases fast <;> exact front.keeps_code (c.codeRights .multiply) (c.loaded .multiply)
  · cases fast <;> exact c.codeValid .multiply
  · cases fast <;> exact child_mul_right c
  · rw [power_stack]
    have fits := c.stackAvailable
    rw [BitVec.toNat_sub]
    change 936 ≤ (2 ^ 64 - 64 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64
    omega
  · intro p h
    obtain ⟨valid, reads⟩ := c.stackRead p (child_frame_allowed c p h)
    exact ⟨valid, reads, .inr (.inl h)⟩
  · intro p h
    obtain ⟨valid, writes⟩ := c.stackWrite p (child_frame_allowed c p h)
    exact ⟨valid, writes, .inl h⟩
  · intro p h
    obtain ⟨valid, writes⟩ := c.outputWrite p (child_result_allowed c p h)
    exact ⟨valid, writes, .inr h⟩
  · rw [power_input]
    exact fun p h => c.disjoint p ⟨child_result_allowed c p h.1, h.2⟩
  · rw [power_input]
    exact fun p h => c.stackInput p ⟨child_frame_allowed c p h.1, h.2⟩
  · rw [power_output]
    exact fun p h => c.stackOutput p ⟨child_frame_allowed c p h.1, h.2⟩
  · rw [power_frame, power_slot]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 936 + 8 ≤ 1000; decide)
  · rw [power_output, power_slot]
    exact fun p h => c.stackOutput p ⟨inner_in_frame c h.2, h.1⟩
  · rw [power_output]
    exact c.outputAligned
  · change (readLimbs cpu.mem (oneArea fast base).base).value = _
    rw [limbs_kept _ _ _ c.montgomeryOne.extent (by change 48 ≤ 48; decide) (fun p hit => constants_stable c p (.inr (.inl hit)))]
    exact c.oneMatch
  · have same := limbs_kept c.cpu.mem cpu.mem (poolArea fast base) c.constants.extent
        (by cases fast <;> change 48 ≤ 56 <;> decide) (fun p hit => constants_stable c p (.inr (.inr hit)))
    cases fast with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [product_base]
      rw [standard_modulus_limbs]
      change readLimbs cpu.mem (poolArea false base).base = _
      rw [same]
      have h := c.poolMatch
      simp only [Bool.false_eq_true, if_false] at h
      rw [standard_modulus_limbs] at h
      exact h
    | true =>
      simp only [if_true]
      rw [product_base]
      rw [adx_modulus_limbs]
      change readLimbs cpu.mem (poolArea true base).base = _
      rw [same]
      have h := c.poolMatch
      simp only [if_true] at h
      rw [adx_modulus_limbs] at h
      exact h
  · have same := read_word_of_agreement c.cpu.mem cpu.mem (poolArea fast base) c.constants.extent
        (fun p hit => constants_stable c p (.inr (.inr hit))) 48 (by cases fast <;> change 48 + 8 ≤ 56 <;> decide)
    cases fast with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [product_base]
      have h := c.inverseMatch
      simp only [Bool.false_eq_true, if_false] at h
      rw [standard_inverse_address]
      change cpu.mem.readSize .q ((poolArea false base).base + 48#64) = _
      rw [same]
      rw [standard_inverse_address] at h
      exact h
    | true =>
      simp only [if_true]
      rw [product_base]
      have h := c.inverseMatch
      simp only [if_true] at h
      rw [adx_inverse_address]
      change cpu.mem.readSize .q ((poolArea true base).base + 48#64) = _
      rw [same]
      rw [adx_inverse_address] at h
      exact h
  · rw [power_input, power_input_value]
    exact canonical

end Crypto.BlsFpInverse.X86_64.Standard
