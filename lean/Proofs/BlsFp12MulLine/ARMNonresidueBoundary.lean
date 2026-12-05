import Proofs.BlsFp12MulLine.ARMAddSub


namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul.ARM64 (packed_words words_injective)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2MulNr.ARM64
  (Boundary CopyAccess ReturnAccess temporary input output field extension pool)

theorem nonresidue_stack {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).scratch) :
    BlsFp2MulNr.ARM64.stack s = slice (stack c.cpu) 240 144 := by
  change (⟨s.sp - 144#64, 144⟩ : Region) = ⟨c.cpu.sp - 1824#64 + 240#64, 144⟩
  rw [sp]
  congr 1
  change c.cpu.sp - 1440#64 - 144#64 = _
  bv_omega

theorem nonresidue_stack_valid {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).scratch) : (BlsFp2MulNr.ARM64.stack s).Valid := by
  rw [nonresidue_stack c sp]
  exact slice_valid _ _ _ c.stackValid (by change 240+144 ≤ 1824; decide) (by decide)

theorem nonresidue_child {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).scratch) (p : Word) :
    (BlsFp2MulNr.ARM64.stack s).Contains p → (layout c.cpu).child.Contains p := by
  rw [nonresidue_stack c sp]
  have eq : (slice (stack c.cpu) 240 144) = slice (layout c.cpu).child 240 144 := by
    change (⟨c.cpu.sp - 1824#64 + 240#64, 144⟩ : Region) =
      ⟨c.cpu.sp - 1824#64 + 0#64 + 240#64, 144⟩
    rw [BitVec.add_zero]
  rw [eq]
  exact slice_inside _ _ _ (child_valid c) (by change 240+144 ≤ 384; decide) (by decide) p

theorem nonresidue_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64Twist2Delta) :
    pool s.pc = (constants base).base := by
  rw [pool, pc]
  change base + BitVec.ofInt 64 arm64Twist2Delta +
      BitVec.ofInt 64 (BlsFp2MulNr.arm64SubDelta + BlsFpSub.arm64ModulusOffset) =
    base + BitVec.ofInt 64 arm64Mul2Delta + BitVec.ofInt 64 BlsFp2Mul.arm64ModulusOffset
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1

private theorem aligned_delta (p : Word) (offset : Nat) (po : p.toNat % 16 = 0)
    (oo : offset % 16 = 0) (small : offset < 2^64) :
    (p - BitVec.ofNat 64 offset) &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change _ % 16 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  have dv : 16 ∣ 2^64 - offset := Nat.dvd_sub (by decide) (Nat.dvd_of_mod_eq_zero oo)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, po]

theorem nonresidue_access {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a : Operand) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s (.fp2 d (.twist a)))
    (can : (BlsFp6Neg.readFp2 s.mem (a.address (layout c.cpu))).canonical) :
    Boundary s ∧ CopyAccess s ∧ ReturnAccess s ∧ s.spAligned = true ∧
      ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true := by
  let r := BlsFp2MulNr.ARM64.stack s
  have rs := nonresidue_stack_valid c go.stack
  have ins := nonresidue_child c go.stack
  have inp : extension (input s) = fp2Region (a.address (layout c.cpu)) := by
    change fp2Region (s.readReg64 .x1) = _
    rw [go.first]
    rfl
  have dst : extension (output s) = fp2Region (d.address (layout c.cpu)) := by
    change fp2Region (s.readReg64 .x0) = _
    rw [go.output]
    rfl
  have iv := a.valid (layout_valid c)
  have ov := (Operand.writable d).valid (layout_valid c)
  have plc := nonresidue_pool go.pc
  have lowPool : field (pool s.pc) = slice (constants base) 0 48 := by
    rw [plc]
    simp [field, slice]
  have pv : (field (pool s.pc)).Valid := by
    rw [lowPool]
    exact slice_valid _ _ _ c.constantsValid (by change 0+48 ≤ 56; decide) (by decide)
  have pIn (p : Word) : (field (pool s.pc)).Contains p → (constants base).Contains p := by
    rw [lowPool]
    exact slice_inside _ _ _ c.constantsValid (by change 0+48 ≤ 56; decide) (by decide) p
  have rRead (p : Word) (h : r.Contains p) : s.mem.canRead p 1 = true :=
    ctx.readable p 1 (c.readStack p (child_inside c p (ins p h)))
  have rWrite (p : Word) (h : r.Contains p) : s.mem.canWrite p 1 = true :=
    write_ok ctx p 1 (c.writeStack p (child_inside c p (ins p h)))
  have sa := aligned_delta s.sp 0 (go.stack ▸ c.workAligned) (by decide) (by decide)
  have fa := aligned_delta s.sp 96 (go.stack ▸ c.workAligned) (by decide) (by decide)
  have lr (high : Bool) (j : Fin 6) :
      s.mem.canRead (input s + (if high then 48#64 else 0#64) + BitVec.ofNat 64 (8*j.val)) 8 = true := by
    have hj := j.isLt
    cases high
    · simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
      rw [input, go.first]
      exact caller_region_read _ _ iv (read_pair c ctx a) _ _ (by change 8*j.val+8 ≤ 96; omega)
    · simp only [if_true]
      rw [input, go.first, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_read _ _ iv (read_pair c ctx a) _ _ (by change 48+8*j.val+8 ≤ 96; omega)
  have wr (high : Bool) (j : Fin 6) :
      s.mem.canWrite (output s + (if high then 48#64 else 0#64) + BitVec.ofNat 64 (8*j.val)) 8 = true := by
    have hj := j.isLt
    cases high
    · simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
      rw [output, go.output]
      exact caller_region_write _ _ ov (operation_write c ctx (.fp2 d (.twist a))) _ _ (by change 8*j.val+8 ≤ 96; omega)
    · simp only [if_true]
      rw [output, go.output, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_write _ _ ov (operation_write c ctx (.fp2 d (.twist a))) _ _ (by change 48+8*j.val+8 ≤ 96; omega)
  refine ⟨⟨inp.symm ▸ iv, dst.symm ▸ ov, rs, pv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨go.live, beq_iff_eq.mpr fa, ?_⟩, ?_, ?_⟩
  · rw [inp]; exact fun p h => a.child_apart (layout_valid c) p ⟨ins p h.1, h.2⟩
  · rw [dst]; exact fun p h => (Operand.writable d).child_apart (layout_valid c) p ⟨ins p h.1, h.2⟩
  · exact fun p h => c.stackConstants p ⟨child_inside c p (ins p h.1), pIn p h.2⟩
  · rw [dst]; exact fun p h => output_constants c (.fp2 d (.twist a)) p ⟨h.1, pIn p h.2⟩
  · intro j; simpa only [Bool.false_eq_true, if_false, BitVec.add_zero, Nat.mul_comm] using lr false j
  · intro j; simpa only [if_true, Nat.mul_comm] using lr true j
  · intro j
    exact caller_region_read _ _ pv (fun p h => ctx.readable p 1 (c.readConstants p (pIn p h))) _ _
      (by change _ ≤ 48; have := j.isLt; omega)
  · intro j
    exact caller_region_write _ _ rs rWrite _ _ (by change _ ≤ 144; have := j.isLt; omega)
  · intro j; simpa only [if_true, Nat.mul_comm] using wr true j
  · rw [BlsFp2MulNr.ARM64.readCoefficients, input, go.first]
    exact can
  · apply words_injective
    rw [plc, ← packed_words, ctx.modulus, BlsFpNeg.modulusWords_value]
  · intro j
    exact caller_region_read _ _ rs rRead _ _ (by change _ ≤ 144; have := j.isLt; omega)
  · intro j; simpa only [Bool.false_eq_true, if_false, BitVec.add_zero, Nat.mul_comm] using wr false j
  · intro j
    have eq : s.sp - 96#64 = r.base + 48#64 := by change s.sp - 96#64 = s.sp - 144#64 + 48#64; bv_omega
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ rs rRead _ _ (by change _ ≤ 144; have := j.isLt; omega)
  · apply beq_iff_eq.mpr
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero] using sa
  · intro j
    have eq : s.sp - 96#64 = r.base + 48#64 := by change s.sp - 96#64 = s.sp - 144#64 + 48#64; bv_omega
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ rs rWrite _ _ (by change _ ≤ 144; have := j.isLt; omega)

end Crypto.BlsFp12MulLine.ARM64
