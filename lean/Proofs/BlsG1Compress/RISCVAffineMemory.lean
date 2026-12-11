import Proofs.BlsG1Compress.RISCVCall

namespace Crypto.BlsG1Compress.RISCV64

set_option maxRecDepth 20000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

theorem input_limbs {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (off : Nat) (fits : off + 48 ≤ 144) :
    readLimbs s.mem ((input c.cpu).base + BitVec.ofNat 64 off) =
      readLimbs c.cpu.mem ((input c.cpu).base + BitVec.ofNat 64 off) := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ _ _ c.inputWindow.extent fits)
  intro p held
  exact ctx.input p (regionSlice_inside _ _ _ c.inputWindow.extent fits p held)

theorem affine_point {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (src : s.reg 10#5 = (input c.cpu).base) : Crypto.BlsG1Affine.RISCV64.inputPoint s = point c.cpu := by
  have x := input_limbs c ctx 0 (by decide)
  have y := input_limbs c ctx 48 (by decide)
  have z := input_limbs c ctx 96 (by decide)
  change readLimbs s.mem ((input c.cpu).base + 0#64) = _ at x
  simp only [BitVec.add_zero] at x
  change Crypto.BlsG1Neg.Point.mk (readLimbs s.mem (s.reg 10#5 + 0#64)).bytes
    (readLimbs s.mem (s.reg 10#5 + 48#64)).bytes (readLimbs s.mem (s.reg 10#5 + 96#64)).bytes = _
  rw [BitVec.add_zero, src, x, y, z]
  rfl

theorem constants_stable {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s) : AffineConstants base s := by
  have known := c.affineConstants
  have ex : readLimbs s.mem (exponentArea base).base = readLimbs c.cpu.mem (exponentArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ known.exponent.extent
    exact fun p h => ctx.constants p (.inl (.inl h))
  have one : readLimbs s.mem (oneArea base).base = readLimbs c.cpu.mem (oneArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ known.one.extent
    exact fun p h => ctx.constants p (.inl (.inr (.inl h)))
  have modValid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have h := known.modulus.extent
    change (modulusArea base).base.toNat + 56 ≤ 2^64 at h
    change (modulusArea base).base.toNat + 48 ≤ 2^64
    omega
  have mod : readLimbs s.mem (modulusArea base).base = readLimbs c.cpu.mem (modulusArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ modValid
    intro p h
    apply ctx.constants p ∘ Or.inl ∘ Or.inr ∘ Or.inr
    have upper := h.2
    change p.toNat < (modulusArea base).base.toNat + 48 at upper
    exact ⟨h.1, by change p.toNat < (modulusArea base).base.toNat + 56; omega⟩
  have inv : s.mem.read64 ((modulusArea base).base + 48#64) =
      c.cpu.mem.read64 ((modulusArea base).base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply ctx.constants _ ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ known.modulus.extent _ (by change 48 + i.val < 56; have := i.isLt; omega)
  exact ⟨known.exponent, known.one, known.modulus, (congrArg Crypto.BlsFpNeg.Words.value ex).trans known.exponentValue,
    (congrArg Crypto.BlsFpNeg.Words.value one).trans known.oneValue, mod.trans known.modulusValue,
    inv.trans known.inverseValue⟩

end Crypto.BlsG1Compress.RISCV64
