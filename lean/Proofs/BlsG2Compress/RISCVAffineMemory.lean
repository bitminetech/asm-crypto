import Proofs.BlsG2Compress.RISCVCall

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

theorem input_limbs {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (off : Nat) (fits : off + 48 ≤ 288) :
    readLimbs s.mem ((input c.cpu).base + BitVec.ofNat 64 off) =
      readLimbs c.cpu.mem ((input c.cpu).base + BitVec.ofNat 64 off) := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ _ _ c.inputWindow.extent fits)
  intro p held
  exact ctx.input p (regionSlice_inside _ _ _ c.inputWindow.extent fits p held)

set_option maxRecDepth 16000 in
theorem affine_point {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (src : s.reg 10#5 = (input c.cpu).base) : Crypto.BlsG2Affine.RISCV64.inputPoint s = point c.cpu := by
  have pieces (i : Fin 3) :
      Crypto.BlsFp6Neg.readFp2 s.mem (Crypto.BlsFp6Neg.coefficientRegion (input c.cpu).base i).base =
        Crypto.BlsFp6Neg.readFp2 c.cpu.mem (Crypto.BlsFp6Neg.coefficientRegion (input c.cpu).base i).base := by
    apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (Crypto.BlsFp6Neg.fp2_boundary c.inputWindow.extent i)
    intro p hit
    exact ctx.input p (Crypto.BlsFp6Neg.coefficient_in_full c.inputWindow.extent i hit)
  have read : Crypto.BlsFp6Neg.readFp6 s.mem (input c.cpu).base =
      Crypto.BlsFp6Neg.readFp6 c.cpu.mem (input c.cpu).base := by
    unfold Crypto.BlsFp6Neg.readFp6
    rw [funext pieces]
  unfold Crypto.BlsG2Affine.RISCV64.inputPoint Crypto.BlsG2Affine.RISCV64.inputValue point
  rw [show (Crypto.BlsG2Affine.RISCV64.layout s).inputBase = s.reg 10#5 from rfl, src, read]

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

end Crypto.BlsG2Compress.RISCV64
