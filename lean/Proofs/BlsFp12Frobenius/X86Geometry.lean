import Proofs.BlsFp12Frobenius.X86Linked

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

theorem temporary_base (s : Cpu) : (temporary s).base = scratch s := by
  change s.regs.get .rsp - 472#64 + 320#64 = s.regs.get .rsp - 152#64
  bv_omega

theorem temporary_region (s : Cpu) : temporary s = fp2Region (scratch s) := by
  change (⟨(temporary s).base, 96⟩ : Region) = ⟨scratch s, 96⟩
  rw [temporary_base]

theorem spill_base (s : Cpu) : (spill s).base = s.regs.get .rsp - 48#64 := by
  change s.regs.get .rsp - 472#64 + 424#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem temporary_inside {base : Val} (c : Invocation base) (p : Val) :
    (temporary c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 320 96 c.stackValid (by change 416 ≤ 472; decide) (by decide) p

theorem temporary_valid {base : Val} (c : Invocation base) : (temporary c.cpu).Valid :=
  slice_valid _ 320 96 c.stackValid (by change 416 ≤ 472; decide) (by decide)

theorem child_inside {base : Val} (c : Invocation base) (p : Val) :
    (child c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 0 320 c.stackValid (by change 320 ≤ 472; decide) (by decide) p

theorem child_valid {base : Val} (c : Invocation base) : (child c.cpu).Valid :=
  slice_valid _ 0 320 c.stackValid (by change 320 ≤ 472; decide) (by decide)

theorem spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (spill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 424 48 c.stackValid (by change 472 ≤ 472; decide) (by decide) p

theorem spill_valid {base : Val} (c : Invocation base) : (spill c.cpu).Valid :=
  slice_valid _ 424 48 c.stackValid (by change 472 ≤ 472; decide) (by decide)

theorem temporary_child {base : Val} (c : Invocation base) : (child c.cpu).Disjoint (temporary c.cpu) :=
  slices_disjoint _ 0 320 320 96 c.stackValid (by decide) (by change 416 ≤ 472; decide) (by decide) (by decide)

theorem temporary_spill {base : Val} (c : Invocation base) : (temporary c.cpu).Disjoint (spill c.cpu) :=
  slices_disjoint _ 320 96 424 48 c.stackValid (by decide) (by change 472 ≤ 472; decide) (by decide) (by decide)

theorem child_spill {base : Val} (c : Invocation base) : (child c.cpu).Disjoint (spill c.cpu) :=
  slices_disjoint _ 0 320 424 48 c.stackValid (by decide) (by change 472 ≤ 472; decide) (by decide) (by decide)

theorem callee_link {initial s : Cpu} (sp : s.regs.get .rsp = scratch initial - 8#64) :
    BlsFp2MulStandard.X86_64.linkRegion s = slice (child initial) 312 8 := by
  change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨initial.regs.get .rsp - 472#64 + 0#64 + 312#64, 8⟩
  rw [sp, scratch]
  congr 1
  bv_omega

theorem callee_stack {initial s : Cpu} (sp : s.regs.get .rsp = scratch initial - 8#64) :
    BlsFp2MulStandard.X86_64.stackRegion s = slice (child initial) 0 312 := by
  change (⟨s.regs.get .rsp - 312#64, 312⟩ : Region) = ⟨initial.regs.get .rsp - 472#64 + 0#64 + 0#64, 312⟩
  rw [sp, scratch]
  congr 1
  bv_omega

theorem code_held {base : Val} (c : Invocation base) : ImageBorrow base (parameters base c.cpu) := by
  constructor
  intro i j fit
  exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fit⟩)

theorem pool_matches (base : Val) : (Table.region base .negPool).base =
    negateSite base + BitVec.ofNat 64 BlsFpNeg.StandardImage.x86ModulusOffset := by
  simp [Table.region, multiplySite, negateSite, x86MultiplyDelta, negDelta, BlsFpNeg.StandardImage.x86ModulusOffset,
    BitVec.add_assoc]

end Crypto.BlsFp12Frobenius.X86_64
