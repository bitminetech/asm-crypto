import Proofs.BlsFp6Inverse.ARMAddSubAccess
import Proofs.BlsFp2MulNr.ARMTrace

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2MulNr.ARM64
  (Boundary CopyAccess ReturnAccess temporary input output field extension pool)

theorem nonresidue_pool {base : Address} {s : State}
    (pc : s.pc = childBase base arm64NonresidueDelta) : pool s.pc = (scalarPool base).base := by
  rw [pool, pc, scalarPool, ← multiply_constants]
  change base + BitVec.ofInt 64 arm64NonresidueDelta +
      BitVec.ofInt 64 (Crypto.BlsFp2MulNr.arm64SubDelta + Crypto.BlsFpSub.arm64ModulusOffset) =
    base + BitVec.ofInt 64 arm64MulDelta + BitVec.ofInt 64 Crypto.BlsFp2Mul.arm64ModulusOffset
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1

theorem nonresidue_access {base : Address} (c : Invocation base) {s : State}
    (i : Fin 8) (a : Operand) (ctx : Context base c.cpu s)
    {offset : Nat} (go : Entered base c.cpu s ⟨i, .nonresidue a⟩ offset)
    (readA : a.group ≠ .result)
    (can : reduced (read (layout c.cpu) s.mem a)) :
    Boundary s ∧ CopyAccess s ∧ ReturnAccess s ∧ s.spAligned = true ∧
      ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
  let r := BlsFp2MulNr.ARM64.stack s
  have rs : r.Valid := child_frame_valid c go.pointers 144 (by decide) (by decide)
  have ins (p : Address) (held : r.Contains p) : (layout c.cpu).child.Contains p :=
    child_frame_inside c go.pointers 144 (by decide) (by decide) p held
  let out := Operand.work i
  have first := go.argument1 a rfl
  have dest := go.argument0 out rfl
  have writeOut : out.group ≠ .input := Operand.work_writable i
  have valid := valid_layout c
  have inp : extension (input s) = a.region (layout c.cpu) := by
    change fp2Region (s.readReg64 .x1) = _
    rw [first]
    rfl
  have dst : extension (output s) = out.region (layout c.cpu) := by
    change fp2Region (s.readReg64 .x0) = _
    rw [dest]
    rfl
  have iv := a.valid valid
  have ov := out.valid valid
  have plc := nonresidue_pool go.pc
  have lowPool : field (pool s.pc) = slice (scalarPool base) 0 48 := by
    rw [plc]
    simp [field, slice]
  have pv : (field (pool s.pc)).Valid := by
    rw [lowPool]
    exact slice_valid _ _ _ c.modulusValid (by change 0+48 ≤ 56; decide) (by decide)
  have pIn (p : Address) : (field (pool s.pc)).Contains p → (scalarPool base).Contains p := by
    rw [lowPool]
    exact slice_inside _ _ _ c.modulusValid (by change 0+48 ≤ 56; decide) (by decide) p
  have rRead (p : Address) (h : r.Contains p) : s.mem.canRead p 1 = true :=
    ctx.read p (c.readStack p (child_inside c p (ins p h)))
  have rWrite (p : Address) (h : r.Contains p) : s.mem.canWrite p 1 = true :=
    ctx.write p (c.writeStack p (child_inside c p (ins p h)))
  have sa := work_aligned c go.pointers
  have fa := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub s.sp 96#64 (eq_of_beq sa) (by decide)
  have lr (high : Bool) (j : Fin 6) :
      s.mem.canRead (input s + (if high then 48#64 else 0#64) + BitVec.ofNat 64 (8*j.val)) 8 = true := by
    have hj := j.isLt
    cases high
    · simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
      rw [input, first]
      exact caller_region_read _ _ iv (ctx.readOperand c a readA) _ _ (by change 8*j.val+8 ≤ 96; omega)
    · simp only [if_true]
      rw [input, first, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_read _ _ iv (ctx.readOperand c a readA) _ _ (by change 48+8*j.val+8 ≤ 96; omega)
  have wr (high : Bool) (j : Fin 6) :
      s.mem.canWrite (output s + (if high then 48#64 else 0#64) + BitVec.ofNat 64 (8*j.val)) 8 = true := by
    have hj := j.isLt
    cases high
    · simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
      rw [output, dest]
      exact caller_region_write _ _ ov (ctx.writeOperand c out writeOut) _ _ (by change 8*j.val+8 ≤ 96; omega)
    · simp only [if_true]
      rw [output, dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_write _ _ ov (ctx.writeOperand c out writeOut) _ _ (by change 48+8*j.val+8 ≤ 96; omega)
  refine ⟨⟨inp.symm ▸ iv, dst.symm ▸ ov, rs, pv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨go.live, beq_iff_eq.mpr fa, ?_⟩, ?_, ?_⟩
  · rw [inp]; exact fun p h => Operand.outsideChild valid a h.2 (ins p h.1)
  · rw [dst]; exact fun p h => Operand.outsideChild valid out h.2 (ins p h.1)
  · exact fun p h => c.noConstantWrite p (.inr (child_inside c p (ins p h.1))) (.inl (.inr (.inr (pIn p h.2))))
  · rw [dst]; exact fun p h => c.noConstantWrite p (writable_op c out writeOut p h.1) (.inl (.inr (.inr (pIn p h.2))))
  · intro j; simpa only [Bool.false_eq_true, if_false, BitVec.add_zero, Nat.mul_comm] using lr false j
  · intro j; simpa only [if_true, Nat.mul_comm] using lr true j
  · intro j
    exact caller_region_read _ _ pv (fun p h => ctx.read p (c.readConstants p (.inl (.inr (.inr (pIn p h)))))) _ _
      (by change _ ≤ 48; have := j.isLt; omega)
  · intro j
    exact caller_region_write _ _ rs rWrite _ _ (by change _ ≤ 144; have := j.isLt; omega)
  · intro j; simpa only [if_true, Nat.mul_comm] using wr true j
  · rw [BlsFp2MulNr.ARM64.readCoefficients, input, first]
    exact can
  · rw [plc]
    exact (constant_fields c ctx).2.2.1.trans c.modulusValue
  · intro j
    exact caller_region_read _ _ rs rRead _ _ (by change _ ≤ 144; have := j.isLt; omega)
  · intro j; simpa only [Bool.false_eq_true, if_false, BitVec.add_zero, Nat.mul_comm] using wr false j
  · intro j
    have eq : s.sp - 96#64 = r.base + 48#64 := by change s.sp - 96#64 = s.sp - 144#64 + 48#64; bv_omega
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ rs rRead _ _ (by change _ ≤ 144; have := j.isLt; omega)
  · exact sa
  · intro j
    have eq : s.sp - 96#64 = r.base + 48#64 := by change s.sp - 96#64 = s.sp - 144#64 + 48#64; bv_omega
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ rs rWrite _ _ (by change _ ≤ 144; have := j.isLt; omega)

end Crypto.BlsFp6Inverse.ARM64
