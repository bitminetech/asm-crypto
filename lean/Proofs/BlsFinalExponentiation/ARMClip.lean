import Proofs.BlsFinalExponentiation.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live code_view
  restrict_byte_read restrict_byte_write readFp6_view readWords_view view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8 view_read_coefficients
  default_view_read_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

theorem extent (base : Word) (i : Image) :
    (imageAt base i).base = (imageRegion base i).base ∧
    (imageAt base i).code.length ≤ (imageRegion base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl,le_of_eq rfl⟩
  | inverse i => exact BlsFp12Inverse.ARM64.Ambient.image_extent (inverseBase base) i
  | multiply i => exact BlsFp12MulStandard.ARM64.pow_extent (multiplyBase base) i
  | conjugate i =>
    cases i with
    | wrapper => exact ⟨rfl,le_of_eq rfl⟩
    | callee =>
      refine ⟨rfl,?_⟩
      change (BlsFp6NegStandard.ARM64.program (BlsFp12Conjugate.ARM64.calleeAddr (conjugateBase base))).code.length ≤ 704
      simp only [BlsFp6NegStandard.ARM64.program,Crypto.Poly1305.ARM64.routineImage,Crypto.HMACSHA256.ARM64.programAt]
      decide +kernel
  | frobenius i => exact BlsFp12Frobenius.ARM64.Ambient.image_extent (frobeniusBase base) i
  | power i => exact BlsFp12CyclotomicPow.ARM64.Ambient.image_extent (powerBase base) i

theorem TableData.viewed {base : Word} {m : Arm64.Memory} (h : TableData base m) (sc : BorrowScope) :
    TableData base (restrictMem sc m) := by
  constructor
  · intro i; rw [restricted_read64]; exact h.exponents i
  · constructor
    · rw [default_view_read_words]; exact h.inv.inverseExponent
    · rw [default_view_read_words]; exact h.inv.inverseOne
    · rw [default_view_read_words]; exact h.inv.inverseModulus
    · rw [restricted_read64]; exact h.inv.inverseWord
    · rw [readWords_view]; exact h.inv.inverseSquare
    · intro i; rw [default_view_read_words]; exact h.inv.moduli i
    · rw [restricted_read64]; exact h.inv.squareWord
    · rw [restricted_read64]; exact h.inv.inverseProductWord
    · rw [readWords_view]; exact h.inv.modulusValue
    · rw [restricted_read64]; exact h.inv.inverseValue
    · rw [readWords_view]; exact h.inv.squareValue
  · constructor
    · intro i; rw [default_view_read_words]; exact h.mul.moduli i
    · rw [readWords_view]; exact h.mul.modulusValue
    · rw [restricted_read64]; exact h.mul.inverseValue
    · rw [readWords_view]; exact h.mul.squareValue
  · rw [default_view_read_words]; exact h.conjugate
  · constructor
    · intro i; rw [view_read_coefficients]; exact h.frobenius.tableWords i
    · intro i; simpa only [Arm64.Memory.read16, restricted_read8] using h.frobenius.offsets i
    · intro i; simpa only [Arm64.Memory.read16, restricted_read8] using h.frobenius.degrees i
    · rw [readWords_view]; exact h.frobenius.negValue
    · rw [readWords_view]; exact h.frobenius.modulusValue
    · rw [restricted_read64]; exact h.frobenius.inverseValue
    · rw [readWords_view]; exact h.frobenius.squareValue
  · constructor
    · intro i; rw [default_view_read_words]; exact h.power.scalarMatch i
    · intro i; rw [default_view_read_words]; exact h.power.productMatch i
    · rw [default_view_read_words]; exact h.power.squareMatch
    · rw [BlsFp12CyclotomicPow.ARM64.readWords,readWords_view]; exact h.power.oneValue
    · intro i
      simp only [BlsFp12CyclotomicPow.ARM64.readWords,readWords_view,restricted_read64]
      exact h.power.modulusValue i
    · intro i
      simp only [BlsFp12CyclotomicPow.ARM64.readWords,readWords_view]
      exact h.power.squaresValue i

variable {base : Word}

def scope (c : Invocation base) := parameters base c.cpu c.size

noncomputable def clipped (c : Invocation base) : Invocation base := by
  refine { c with
    cpu := view (scope c) c.cpu, extent := ?_,canonical := ?_,loaded := ?_,
    tables := c.tables.viewed (scope c),readConstants := ?_,readInput := ?_,
    readExclusive := ?_,writeExclusive := ?_ }
  · rw [view_mem,view_reg,restricted_read64,c.extent]
  · intro i
    rw [view_mem,view_reg,readFp6_view]
    exact c.canonical i
  · intro i
    apply code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i,?_⟩)
    change (imageRegion base i).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
    rw [(extent base i).1]
    exact caller_region_contains_offset _ (c.placement.code i) j (Nat.lt_of_lt_of_le hj (extent base i).2)
  · exact fun p hit => restrict_byte_read (.inl (.inr (.inl hit))) (c.readConstants p hit)
  · exact fun p hit => restrict_byte_read (.inl (.inr (.inr hit))) (c.readInput p hit)
  · exact fun p hit => restrict_byte_read (.inr hit) (c.readExclusive p hit)
  · exact fun p hit => restrict_byte_write hit (c.writeExclusive p hit)

theorem clipped_permissions (c : Invocation base) :
    ScopedPermissions (scope c) (clipped c).cpu.mem := view_scoped (scope c) c.cpu.mem

end Crypto.BlsFinalExponentiation.ARM64
