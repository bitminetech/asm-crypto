import Proofs.BlsFp12Frobenius.RISCVInvocation

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

theorem temporary_base (s : CPU) : (temporary s).base = scratch s := by
  change s.reg 2#5 - 512#64 + 304#64 = s.reg 2#5 - 208#64
  bv_omega

theorem temporary_region (s : CPU) : temporary s = fp2Region (scratch s) := by
  change (⟨(temporary s).base, 96⟩ : Region) = ⟨scratch s, 96⟩
  rw [temporary_base]

theorem spill_base (s : CPU) : (spill s).base = s.reg 2#5 - 112#64 := by
  change s.reg 2#5 - 512#64 + 400#64 = s.reg 2#5 - 112#64
  bv_omega

theorem temporary_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (temporary c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 304 96 c.stackValid (by change 400 ≤ 512; decide) (by decide) p

theorem temporary_valid {base : Addr} (c : Invocation base) : (temporary c.cpu).Valid :=
  slice_valid _ 304 96 c.stackValid (by change 400 ≤ 512; decide) (by decide)

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (child c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 0 304 c.stackValid (by change 304 ≤ 512; decide) (by decide) p

theorem child_valid {base : Addr} (c : Invocation base) : (child c.cpu).Valid :=
  slice_valid _ 0 304 c.stackValid (by change 304 ≤ 512; decide) (by decide)

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (spill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 400 104 c.stackValid (by change 504 ≤ 512; decide) (by decide) p

theorem spill_valid {base : Addr} (c : Invocation base) : (spill c.cpu).Valid :=
  slice_valid _ 400 104 c.stackValid (by change 504 ≤ 512; decide) (by decide)

theorem temporary_child {base : Addr} (c : Invocation base) : (child c.cpu).Disjoint (temporary c.cpu) :=
  slices_disjoint _ 0 304 304 96 c.stackValid (by decide) (by change 400 ≤ 512; decide) (by decide) (by decide)

theorem temporary_spill {base : Addr} (c : Invocation base) : (temporary c.cpu).Disjoint (spill c.cpu) :=
  slices_disjoint _ 304 96 400 104 c.stackValid (by decide) (by change 504 ≤ 512; decide) (by decide) (by decide)

theorem child_spill {base : Addr} (c : Invocation base) : (child c.cpu).Disjoint (spill c.cpu) :=
  slices_disjoint _ 0 304 400 104 c.stackValid (by decide) (by change 504 ≤ 512; decide) (by decide) (by decide)

theorem callee_stack {initial s : CPU} (sp : s.reg 2#5 = scratch initial) :
    BlsFp2MulStandard.RISCV64.stack s = child initial := by
  change (⟨s.reg 2#5 - 304#64, 304⟩ : Region) = ⟨initial.reg 2#5 - 512#64 + 0#64, 304⟩
  rw [sp, scratch]
  congr 1
  bv_omega

theorem code_held {base : Addr} (c : Invocation base) (im : Image) (i : Nat)
    (fit : i < (im.region base).bytes) :
    (parameters base c.cpu).protected (im.base base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨im, caller_region_contains_offset _ (c.codeValid im) _ fit⟩)

theorem pool_matches (base : Addr) : (Table.region base .negPool).base =
    negateSite base + BitVec.ofNat 64 BlsFpNeg.StandardImage.riscvModulusOffset := by
  simp [Table.region, multiplySite, negateSite, riscvMultiplyDelta, riscvNegateDelta, BlsFpNeg.StandardImage.riscvModulusOffset,
    BitVec.add_assoc]

end Crypto.BlsFp12Frobenius.RISCV64
