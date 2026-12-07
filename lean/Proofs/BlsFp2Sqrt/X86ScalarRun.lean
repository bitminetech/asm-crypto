import Proofs.BlsFp2Sqrt.X86ScalarGrants
import Proofs.BlsFp2Inverse.X86MulStage
import Proofs.BlsFp2Square.X86ScalarResult
import Proofs.BlsFp2Mul.X86ScalarRegisters

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp2Inverse.X86_64 (spill_keeps spill_within)
open Crypto.BlsFpMul.X86_64 (Inputs pushed scratchRegion savedBase readLimbs pack_words)
open Crypto.BlsFpInverse.X86_64 (limbs_kept)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 20000

theorem scalar_return {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : entry.mem.readSize .q (entry.regs.get .rsp) = resume i base := by
  rw [reg.memory, reg.stack]
  exact readSize_writeSize_q _ _ _

theorem scalar_resume {base : Val} (c : Invocation base) (i : Site) : canonical (resume i base) = true := by
  exact ((wrapper_rights c).code _ (by fin_cases i <;> decide +kernel)).1

private theorem mul_room {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : (BlsFpMul.X86_64.stackRegion entry).Valid := by
  rw [multiply_stack reg]
  exact regionSlice_valid _ _ _ (frame_valid c) (by change 952 + 64 ≤ 1264; decide)

theorem mul_inside {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) (p : Val) (inside : (BlsFpMul.X86_64.stackRegion entry).Contains p) :
    (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 952 + 64 ≤ 1264; decide) p
    (multiply_stack reg ▸ inside)

theorem scratch_room {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : (scratchRegion entry).Valid := by
  have slice : scratchRegion entry = regionSlice (BlsFpMul.X86_64.stackRegion entry) 0 56 := by
    change (⟨savedBase entry, 56⟩ : Region) = ⟨savedBase entry + 0#64, 56⟩
    rw [BitVec.add_zero]
  rw [slice]
  exact regionSlice_valid _ _ _ (mul_room reg) (by change 0 + 56 ≤ 64; decide)

theorem scratch_operand {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) (p : Pointer) : (scratchRegion entry).Disjoint (operandArea base c.cpu p) := by
  intro q cell
  have stack := spill_within entry q cell.1
  cases p with
  | input j => exact c.stackInput q ⟨mul_inside reg q stack, coefficient_inside c j q cell.2⟩
  | sqrtExponent =>
    exact c.exclusiveShared q (.inl (mul_inside reg q stack)) (.inr (.inl (.inl cell.2)))
  | work j =>
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 952 + 64 ≤ 1016 + 48 * Fin.val j; omega)
      (by have := j.isLt; change 1016 + 48 * Fin.val j + 48 ≤ 1264; omega)
      q ⟨multiply_stack reg ▸ stack, cell.2⟩

theorem scratch_right {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : (scratchRegion entry).Disjoint (rightArea base c.cpu i) := by
  unfold rightArea
  split
  · exact fun p h => c.exclusiveShared p (.inl (mul_inside reg p (spill_within entry p h.1)))
      (.inr (.inl (.inr (.inl h.2))))
  · exact scratch_operand reg _

theorem multiply_inputs {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .multiply) (reg : Entered c i s entry) (ctx : Context c entry)
    (right : (readLimbs entry.mem (entry.regs.get .rdx)).value < modulus) : Inputs entry (multiplyAt base) := by
  have addr : entry.rip = multiplyAt base := by rw [reg.target, kind]; rfl
  have operands := scalar_at reg (.inl kind)
  have poolApart : (scratchRegion entry).Disjoint (poolArea base) := by
    exact fun p h => c.exclusiveShared p (.inl (mul_inside reg p (spill_within entry p h.1)))
      (.inr (.inl (.inr (.inr (.inr (.inr h.2))))))
  have pool := spill_keeps entry (scratch_room reg) _ poolApart
  have rhs := spill_keeps entry (scratch_room reg) _ (scratch_right reg)
  refine ⟨reg.live, addr, ?_, ?_, ?_⟩
  · exact (limbs_kept _ _ _ c.pool.extent (by change 48 ≤ 56; decide) pool).trans ctx.pool
  · have same := Crypto.P256.ModPow.X86_64.read_word_of_agreement entry.mem (pushed entry).mem
      (poolArea base) c.pool.extent pool 48 (by change 48 + 8 ≤ 56; decide)
    change (pushed entry).mem.readSize .q (multiplyAt base + BitVec.ofNat 64 BlsFpMul.x86ModulusOffset + 48#64) =
      entry.mem.readSize .q (multiplyAt base + BitVec.ofNat 64 BlsFpMul.x86ModulusOffset + 48#64) at same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
    exact same.trans ctx.inverse
  · rw [pack_words, operands.rhs]
    have value := limbs_kept _ _ _ (scalar_right_readable c i).extent
      (by rw [right_size]) rhs
    rw [value]
    exact operands.rhs ▸ right

set_option maxHeartbeats 5000000 in
theorem multiply_run {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .multiply) (reg : Entered c i s entry) (ctx : Context c entry)
    (input : Inputs entry (multiplyAt base)) :
    let out := execute BlsFpMul.X86_64.code entry
    ∃ (events : List Event) (answer : Words), LinkedReplay (family base) c.authority entry events out ∧
      BlsFpMul.X86_64.NativeResult entry out answer ∧ events = BlsFpMul.X86_64.observe BlsFpMul.X86_64.code entry := by
  have operands := scalar_at reg (.inl kind)
  have dst : BlsFpMul.X86_64.resultRegion entry = slot c.cpu (destination i) := by
    unfold BlsFpMul.X86_64.resultRegion
    rw [operands.dst]
    rfl
  have disjoint : (BlsFpMul.X86_64.stackRegion entry).Disjoint (BlsFpMul.X86_64.resultRegion entry) := by
    rw [multiply_stack reg, dst]
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 952 + 64 ≤ 1016 + 48 * Fin.val (destination i); omega)
      (by have := (destination i).isLt; change 1016 + 48 * Fin.val (destination i) + 48 ≤ 1264; omega)
  have answer := BlsFpMul.X86_64.native_result entry (multiplyAt base) input (mul_room reg)
    (dst.symm ▸ slot_valid c _) disjoint (by rw [scalar_return reg]; exact scalar_resume c i)
  obtain ⟨events, child⟩ := BlsFpMul.X86_64.fragment_replay (off := 0) BlsFpMul.X86_64.image_checked
    (by simpa only [BitVec.add_zero] using input.entry) (ctx.loaded .multiply) (c.codeRights .multiply)
    (BlsFpMul.X86_64.call_grants input (multiply_grants reg operands)) answer.live
  exact ⟨events, _, lift_multiply child, answer, child.observes⟩

end Crypto.BlsFp2Sqrt.X86_64
