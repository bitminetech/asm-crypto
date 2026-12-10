import Proofs.BlsFpSqrt.X86StandardPowerMemory

namespace Crypto.BlsFpSqrt.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (Readable)

theorem child_frame_allowed {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (Crypto.BlsFpPow.X86_64.Standard.frame (powerEntry c)).Contains p) : (frame c.cpu).Contains p :=
  child_write_in_frame c p (.inl h)

theorem child_result_allowed {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry c)).Contains p) : (frame c.cpu).Contains p :=
  child_write_in_frame c p (.inr h)

theorem child_wrap_right {fast : Bool} {base : Val} (c : Invocation fast base) :
    CodeAuthority (Crypto.BlsFpPow.X86_64.Standard.instructions fast) (powerAt fast base) (powerAuthority c) := by
  refine ⟨?_, fun p own => (c.codeRights .power).separate p own.1 ∘ And.left⟩
  intro i h
  obtain ⟨valid, exec⟩ := (c.codeRights .power).code i h
  exact ⟨valid, exec, .inl (.inl (caller_region_contains_offset _ (c.codeValid .power) i h))⟩

theorem child_mul_right {fast : Bool} {base : Val} (c : Invocation fast base) :
    CodeAuthority (imageInstructions fast .multiply) (multiplyAt fast base) (powerAuthority c) := by
  refine ⟨?_, fun p own => (c.codeRights .multiply).separate p own.1 ∘ And.left⟩
  intro i h
  obtain ⟨valid, exec⟩ := (c.codeRights .multiply).code i h
  refine ⟨valid, exec, .inl (.inr (.inl ?_))⟩
  have member := caller_region_contains_offset _ (c.codeValid .multiply) i h
  simpa only [product_area] using member

theorem input_child {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry c)) (powerAuthority c) := by
  rw [power_input c]
  refine ⟨c.input.extent, ?_⟩
  intro p inInput
  obtain ⟨valid, readable⟩ := c.input.read p inInput
  refine ⟨valid, readable, .inl (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))⟩
  rw [power_input c]
  exact ⟨inInput, fun result => c.stackInput p ⟨child_result_allowed c p result, inInput⟩⟩

theorem constants_disjoint {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (owns : (frame c.cpu).Contains p)
    (pool : (exponentArea base).Contains p ∨ (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p) : False := by
  exact c.exclusiveShared p (.inl owns) (.inr (pool.elim Or.inl (fun h => .inr (h.elim Or.inl (fun h => .inr (.inl h))))))

theorem constants_stable {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (pool : (exponentArea base).Contains p ∨ (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p) :
    (powerEntry c).mem.read p = c.cpu.mem.read p :=
  power_keeps_outside c p (fun owns => constants_disjoint c p owns pool)

theorem return_aligned {fast : Bool} {base : Val} (c : Invocation fast base) :
    ((powerEntry c).regs.get .rsp).toNat % 16 = 8 := by
  have avail := c.stackAvailable
  have aligned := c.stackAligned
  rw [(power_registers c).2.2.2.1, BitVec.toNat_sub]
  change ((2 ^ 64 - 160 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 16 = 8
  omega

theorem ret_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.returnArea (powerEntry c)) (powerAuthority c) := by
  refine ⟨power_slot c ▸ inner_valid c, ?_⟩
  intro p inLink
  have inParent := inner_in_frame c (power_slot c ▸ inLink)
  obtain ⟨valid, reads⟩ := c.stackRead p inParent
  exact ⟨valid, reads, .inl (.inr (.inr (.inr (.inr (.inr (.inl inLink))))))⟩

theorem exp_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry c)) (powerAuthority c) := by
  refine ⟨power_exponent c ▸ c.literal.extent, ?_⟩
  intro p inside
  obtain ⟨valid, reads⟩ := c.literal.read p (power_exponent c ▸ inside)
  exact ⟨valid, reads, .inl (.inr (.inr (.inr (.inr (.inl inside)))))⟩

theorem one_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (oneArea fast base) (powerAuthority c) := by
  refine ⟨c.montgomeryOne.extent, ?_⟩
  intro p inside
  obtain ⟨valid, reads⟩ := c.montgomeryOne.read p inside
  exact ⟨valid, reads, .inl (.inr (.inr (.inr (.inl inside))))⟩

theorem pool_readable {fast : Bool} {base : Val} (c : Invocation fast base) :
    Readable (Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powerAt fast base)) (powerAuthority c) := by
  have pool : Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powerAt fast base) = poolArea fast base := rfl
  refine ⟨pool ▸ c.constants.extent, ?_⟩
  intro p inside
  obtain ⟨valid, reads⟩ := c.constants.read p (pool ▸ inside)
  exact ⟨valid, reads, .inl (.inr (.inr (.inl inside)))⟩

theorem standard_pool (base : Val) :
    Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (multiplyAt false base) = poolArea false base := by
  simp [poolArea, Crypto.BlsFpPow.X86_64.Standard.poolArea, product_base]

theorem adx_pool (base : Val) :
    Crypto.BlsFpMul.X86_64.ADX.poolRegion (multiplyAt true base) = poolArea true base := by
  simp [poolArea, Crypto.BlsFpPow.X86_64.Standard.poolArea, product_base]

theorem standard_modulus_limbs (s : Cpu) (base : Val) :
    Crypto.BlsFpMul.X86_64.StandardCall.modulusWords s base =
      Crypto.BlsFpMul.X86_64.readLimbs s.mem (Crypto.BlsFpMul.X86_64.StandardCall.poolRegion base).base := rfl

theorem adx_modulus_limbs (s : Cpu) (base : Val) :
    Crypto.BlsFpMul.X86_64.ADX.modulusWords s base =
      Crypto.BlsFpMul.X86_64.readLimbs s.mem (Crypto.BlsFpMul.X86_64.ADX.poolRegion base).base := rfl

theorem standard_inverse_address (s : Cpu) (base : Val) :
    Crypto.BlsFpMul.X86_64.StandardCall.constantWord s base 48 =
      s.mem.readSize .q ((Crypto.BlsFpMul.X86_64.StandardCall.poolRegion base).base + 48#64) := by
  simp [Crypto.BlsFpMul.X86_64.StandardCall.constantWord, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem adx_inverse_address (s : Cpu) (base : Val) :
    Crypto.BlsFpMul.X86_64.ADX.constantWord s base 48 =
      s.mem.readSize .q ((Crypto.BlsFpMul.X86_64.ADX.poolRegion base).base + 48#64) := by
  simp [Crypto.BlsFpMul.X86_64.ADX.constantWord, Crypto.BlsFpMul.X86_64.ADX.poolRegion,
    BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFpSqrt.X86_64.Standard
