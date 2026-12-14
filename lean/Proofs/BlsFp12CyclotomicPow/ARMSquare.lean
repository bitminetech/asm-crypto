import Proofs.BlsFpPow.ARMMemory
import Proofs.BlsFp12CyclotomicSquareStandard.ARMAmbient
import Proofs.BlsFp12CyclotomicPow.ARMContext
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word slice slice_valid)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped restrict_byte_read restrict_byte_write code_view readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (element isCanonical coefficientAt)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrMul (pack)

structure SquareReady {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = squareBase base
  live : s.status = .Running
  stack : s.sp = (scratch c.cpu).base
  dst : s.readReg64 .x1 = (scratch c.cpu).base
  src : s.readReg64 .x0 = (resultRegion c.cpu).base
  aligned : s.sp.toNat % 16 = 0
  stackAligned : s.spAligned = true
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  link : s.readReg64 .lr = base + 280#64

theorem align16_sub (p delta : Word) (a : p.toNat % 16 = 0) (b : delta.toNat % 16 = 0) :
    (p - delta).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have hi := delta.isLt
  rw [show 2^64 - delta.toNat = 16 * (2^64 / 16 - delta.toNat / 16) by omega, Nat.add_mod, a]
  simp

theorem align16_mask (p : Word) (aligned : p.toNat % 16 = 0) :
    p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem constant_words {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (i : Constant) (n : Nat) (room : 8 * n ≤ (constantRegion base i).bytes) :
    readWords s.mem (constantRegion base i) n = readWords c.cpu.mem (constantRegion base i) n := by
  let r := constantRegion base i
  change 8 * n ≤ r.bytes at room
  have good := c.constantsValid i
  have short : (BlsFp2Mul.ARM64.wordRegion r.base n).Valid := by
    change r.base.toNat + 8 * n ≤ 2^64
    change r.base.toNat + r.bytes ≤ 2^64 at good
    omega
  apply BlsFp2Mul.ARM64.readWords_of_cells _ _ short
  intro p safe
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 8 * n at safe
  exact ctx.constants i p ⟨safe.1, by change _ < r.base.toNat + r.bytes; omega⟩

theorem constant_inverse {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (i : Constant) (room : 56 ≤ (constantRegion base i).bytes) :
    s.mem.read64 ((constantRegion base i).base + 48#64) =
      c.cpu.mem.read64 ((constantRegion base i).base + 48#64) := by
  apply read64_eq_of_cells _
  intro k
  apply ctx.constants i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (c.constantsValid i) _ (by have := k.isLt; omega)


theorem scratch_valid {base : Word} (c : Invocation base) : (scratch c.cpu).Valid :=
  slice_valid _ 2992 576 c.stackValid (by change _ ≤ 3664; decide) (by decide)

theorem scratch_inside {base : Word} (c : Invocation base) (p : Word) :
    (scratch c.cpu).Contains p → (stack c.cpu).Contains p :=
  Crypto.BlsFp12Conjugate.slice_inside _ 2992 576 c.stackValid (by change _ ≤ 3664; decide) (by decide) p

theorem stack_available {base : Word} (c : Invocation base) :
    2992 ≤ (scratch c.cpu).base.toNat := by
  rw [scratch_base, BitVec.toNat_sub_of_le (by change 672 ≤ c.cpu.sp.toNat; have := c.stackAvailable; omega)]
  have := c.stackAvailable
  change 2992 ≤ c.cpu.sp.toNat - 672
  omega

theorem align_image_delta (a : Word) (h : a.toNat % 8 = 0) (d : Word) (aligned : d.toNat % 8 = 0) :
    (a + d).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, h, aligned]

theorem scalar_at {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (k : Constant) (len : 48 ≤ (constantRegion base k).bytes) :
    BlsFpNeg.ARM64.readWords s.mem (constantRegion base k).base =
      BlsFpNeg.ARM64.readWords c.cpu.mem (constantRegion base k).base :=
  Crypto.BlsFpPow.ARM64.read_words_of_cells _ _ _ (c.constantsValid k) len (ctx.constants k)

open Crypto.BlsFp12Mul (coefficient_valid coefficient_inside decode_canonical)
open Crypto.BlsFp12CyclotomicSquareStandard.ARM64 (inputArea outputArea frame layout)

theorem square_stack {base : Word} {c : Invocation base} {s : Arm64.State} (ready : SquareReady c s) :
    frame s = slice (stack c.cpu) 1248 1744 := by
  change (⟨s.sp - 1744#64, 1744⟩ : Region) = _
  rw [ready.stack, scratch_base]
  apply congrArg (fun p => Region.mk p 1744)
  change _ = c.cpu.sp - 3664#64 + 1248#64
  bv_omega

def half (b : Bool) : Fin 2 := if b then 1 else 0

theorem square_input {base : Word} {c : Invocation base} {s : Arm64.State}
    (ready : SquareReady c s) (b : Bool) :
    (layout s).inputBase b = coefficientAt (resultRegion c.cpu).base (half b) := by
  change (if b then s.readReg64 .x0 + 288#64 else s.readReg64 .x0) = _
  rw [ready.src]
  cases b <;> simp [coefficientAt, half]

noncomputable def square_invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : SquareReady c s)
    (canonical : isCanonical s.mem (resultRegion c.cpu).base) :
    BlsFp12CyclotomicSquareStandard.ARM64.Invocation (squareBase base) := by
  have dst : outputArea s = scratch c.cpu := by
    change (⟨s.readReg64 .x1, 576⟩ : Region) = _
    rw [ready.dst]
    rfl
  have src (b : Bool) : inputArea s b = BlsFp6Neg.fullRegion
      (coefficientAt (resultRegion c.cpu).base (half b)) := by
    change (⟨(layout s).inputBase b, 288⟩ : Region) = _
    rw [square_input ready]
    rfl
  have inside b p (h : (inputArea s b).Contains p) : (resultRegion c.cpu).Contains p := by
    rw [src] at h
    exact coefficient_inside c.resultValid (half b) p h
  have align : (squareBase base).toNat % 8 = 0 :=
    align_image_delta base c.alignedImage _ (by decide)
  have work := square_stack_inside c ready.stack
  have owned (p : Word) (h : (BlsFp12CyclotomicSquareStandard.ARM64.scope (squareBase base) s).exclusive p) :
      (stack c.cpu).Contains p := by
    rcases h with h|h
    · exact scratch_inside c p (dst ▸ h)
    · exact work p h
  have pools (p : Word) (h : BlsFp12CyclotomicSquareStandard.ARM64.constantMember (squareBase base) p) :
      ∃ i, (constantRegion base i).Contains p := by
    rcases h with h|h|⟨op,h⟩
    · exact ⟨.squareSquared,h⟩
    · exact ⟨.squareModulus,h⟩
    · exact ⟨.scalar op,h⟩
  refine {
    cpu := s, pc := ready.pc, live := ready.live, alignedPC := by omega
    alignedSP := ready.stackAligned, alignedReturn := ready.returnAligned
    alignedInput := ?_, alignedOutput := ?_, stackAvailable := ?_
    validInput := ?_, validOutput := dst.symm ▸ scratch_valid c
    inputOutput := ?_, inputStack := ?_, outputStack := ?_
    validCode := fun i => c.codeValid (.square i)
    loaded := fun i => ctx.code (.square i), alignedBase := align
    poolValid := c.constantsValid .squareModulus
    scalarPoolValid := fun i => c.constantsValid (.scalar i)
    scalarPoolAligned := c.scalarAligned
    scalarModuli := fun i => (scalar_at ctx (.scalar i) (by cases i <;> exact Nat.le_refl 48)).trans (c.scalarMatch i)
    poolModulus := (scalar_at ctx .squareModulus (by exact (by decide : 48 ≤ 56))).trans c.squareMatch
    poolInverse := (constant_inverse ctx .squareModulus (by exact (by decide : 56 ≤ 56))).trans (c.modulusValue true).2.1
    validSquare := c.constantsValid .squareSquared
    noCodeWrite := fun p h ⟨i, code⟩ => c.stackCode (.square i) p ⟨owned p h,code⟩
    noConstantWrite := ?_
    readInput := fun b p h => ctx.readable p 1 (c.readResult p (inside b p h))
    writeOutput := fun p h => ctx.writable p 1 (c.writeStack p (scratch_inside c p (dst ▸ h)))
    readOutput := fun p h => ctx.readable p 1 (c.readStack p (scratch_inside c p (dst ▸ h)))
    readStack := fun p h => ctx.readable p 1 (c.readStack p (work p h))
    writeStack := fun p h => ctx.writable p 1 (c.writeStack p (work p h))
    readConstants := ?_, canonical := ?_
    squareValue := (congrArg pack (constant_words ctx .squareSquared 12 (by exact (by decide : 8 * 12 ≤ 96)))).trans (c.squaresValue true)
  }
  · intro b
    rw [square_input ready]
    exact align_image_delta _ c.resultAligned _ (by cases b <;> decide)
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [ready.dst, ← ready.stack]
    have := ready.aligned
    omega
  · change 1744 ≤ s.sp.toNat
    rw [ready.stack]
    exact Nat.le_trans (by decide : 1744 ≤ 2992) (stack_available c)
  · intro b
    rw [src]
    exact coefficient_valid c.resultValid _
  · intro b p h
    exact c.stackResult p ⟨scratch_inside c p (dst ▸ h.2), inside b p h.1⟩
  · exact fun b p h => c.stackResult p ⟨work p h.2, inside b p h.1⟩
  · rw [dst, square_stack ready]
    exact fun p h => Crypto.BlsFp12Conjugate.slices_disjoint _ 1248 1744 2992 576 c.stackValid
      (by decide) (by change _ ≤ 3664; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  · intro p h hp
    obtain ⟨i, member⟩ := pools p hp
    exact c.stackConstants i p ⟨owned p h, member⟩
  · intro p hp
    obtain ⟨i, member⟩ := pools p hp
    exact ctx.readable p 1 (c.readConstants i p member)
  · intro b
    rw [square_input ready]
    exact (decode_canonical _).mpr (canonical _)

end Crypto.BlsFp12CyclotomicPow.ARM64
