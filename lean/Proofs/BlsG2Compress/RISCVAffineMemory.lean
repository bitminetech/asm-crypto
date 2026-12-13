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
    exact fun p h => ctx.constants p (.inl (.inl (.inl h)))
  have one : readLimbs s.mem (oneArea base).base = readLimbs c.cpu.mem (oneArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ known.one.extent
    exact fun p h => ctx.constants p (.inl (.inl (.inr (.inl h))))
  have modValid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have h := known.modulus.extent
    change (modulusArea base).base.toNat + 56 ≤ 2^64 at h
    change (modulusArea base).base.toNat + 48 ≤ 2^64
    omega
  have mod : readLimbs s.mem (modulusArea base).base = readLimbs c.cpu.mem (modulusArea base).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ modValid
    intro p h
    apply ctx.constants p ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
    have upper := h.2
    change p.toNat < (modulusArea base).base.toNat + 48 at upper
    exact ⟨h.1, by change p.toNat < (modulusArea base).base.toNat + 56; omega⟩
  have inv : s.mem.read64 ((modulusArea base).base + 48#64) =
      c.cpu.mem.read64 ((modulusArea base).base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply ctx.constants _ ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ known.modulus.extent _ (by change 48 + i.val < 56; have := i.isLt; omega)
  have words (r : Region) (valid : r.Valid) (width : 48 ≤ r.bytes)
      (held : ∀ p, r.Contains p → constantsMember base c.cpu p) :
      readLimbs s.mem r.base = readLimbs c.cpu.mem r.base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ (by
      change r.base.toNat + 48 ≤ 2^64
      change r.base.toNat + r.bytes ≤ 2^64 at valid
      omega)
    intro p h
    exact ctx.constants p (held p ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left width _)⟩)
  have word (r : Region) (valid : r.Valid) (width : 56 ≤ r.bytes)
      (held : ∀ p, r.Contains p → constantsMember base c.cpu p) :
      s.mem.read64 (r.base + 48#64) = c.cpu.mem.read64 (r.base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply ctx.constants _ ∘ held _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)
  exact { known with
    signModulus := (words _ known.signWindow.extent (by change 48 ≤ 56; decide)
      fun _ h => .inr (.inr (.inl h))).trans known.signModulus
    signInverse := (word _ known.signWindow.extent (by change 56 ≤ 56; decide)
      fun _ h => .inr (.inr (.inl h))).trans known.signInverse
    exponentValue := (congrArg Crypto.BlsFpNeg.Words.value ex).trans known.exponentValue
    oneValue := (congrArg Crypto.BlsFpNeg.Words.value one).trans known.oneValue
    modulusValue := mod.trans known.modulusValue
    inverseValue := inv.trans known.inverseValue
    inverseAddMatch := (words _ known.inverseAdd.extent (by change 48 ≤ 48; decide) fun _ h =>
      .inl (.inl (.inr (.inr (.inr (.inl h)))))).trans known.inverseAddMatch
    inverseNegateMatch := (words _ known.inverseNegate.extent (by change 48 ≤ 48; decide) fun _ h =>
      .inl (.inl (.inr (.inr (.inr (.inr h)))))).trans known.inverseNegateMatch
    multiplyModulus := fun op => (words _ (known.multiplyPoolWindow op).extent (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
      fun _ h => .inl (.inr (.inl ⟨op, h⟩))).trans (known.multiplyModulus op)
    squareModulus := fun op => (words _ (known.squarePoolWindow op).extent (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
      fun _ h => .inl (.inr (.inr ⟨op, h⟩))).trans (known.squareModulus op)
    multiplyInverse := (word _ (known.multiplyPoolWindow .multiply).extent (by change 56 ≤ 56; decide)
      fun _ h => .inl (.inr (.inl ⟨.multiply, h⟩))).trans known.multiplyInverse
    squareInverse := (word _ (known.squarePoolWindow .multiply).extent (by change 56 ≤ 56; decide)
      fun _ h => .inl (.inr (.inr ⟨.multiply, h⟩))).trans known.squareInverse }

end Crypto.BlsG2Compress.RISCV64
