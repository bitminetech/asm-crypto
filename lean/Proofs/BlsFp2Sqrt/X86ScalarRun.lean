import Proofs.BlsFp2Sqrt.X86ScalarGrants
import Proofs.BlsFp2Inverse.X86MulStage
import Proofs.BlsFp2Square.X86ScalarResult
import Proofs.BlsFp2Mul.X86ScalarRegisters

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp2Inverse.X86_64 (spill_keeps spill_within)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave scratchRegion savedBase)
open Crypto.BlsFp2Inverse.X86_64 (MulInputs mulCode mulObserve adx_afterSave)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 20000

theorem scalar_return {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : entry.mem.readSize .q (entry.regs.get .rsp) = resume i base := by
  rw [reg.memory, reg.stack]
  exact readSize_writeSize_q _ _ _

theorem scalar_resume {base : Val} (c : Invocation base) (i : Site) : canonical (resume i base) = true := by
  exact ((wrapper_rights c).code _ (by fin_cases i <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)).1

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
  have stack : (BlsFpMul.X86_64.stackRegion entry).Contains q := spill_within entry q cell.1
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

structure ProductResult (s out : Cpu) (answer : Words) : Prop extends BlsFp2Inverse.X86_64.MultiplyResult s out answer where
  r12 : out.regs.get .r12 = s.regs.get .r12
  r13 : out.regs.get .r13 = s.regs.get .r13
  r14 : out.regs.get .r14 = s.regs.get .r14

set_option maxHeartbeats 1700000 in
theorem multiply_inputs {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .multiply) (reg : Entered c i s entry) (ctx : Context c entry)
    (right : (readLimbs entry.mem (entry.regs.get .rsi)).value < modulus) : MulInputs build.adx entry (multiplyAt base) := by
  have addr : entry.rip = multiplyAt base := by rw [reg.target, kind]; rfl
  have operands := scalar_at reg (.inl kind)
  have poolApart : (scratchRegion entry).Disjoint (poolArea base) := by
    exact fun p h => c.exclusiveShared p (.inl (mul_inside reg p (spill_within entry p h.1)))
      (.inr (.inl (.inr (.inr (.inr (.inr (.inl h.2)))))))
  have pool := spill_keeps entry (scratch_room reg) _ poolApart
  have rhs := spill_keeps entry (scratch_room reg) _ (scratch_right reg)
  have same := (limbs_kept _ _ _ c.pool.extent (by rw [pool_size]; decide) pool).trans ctx.pool
  have word := (Crypto.P256.ModPow.X86_64.read_word_of_agreement entry.mem (afterSave entry).mem
      (poolArea base) c.pool.extent pool 48 (by rw [pool_size])).trans ctx.inverse
  have right' : (readLimbs (afterSave entry).mem (entry.regs.get .rsi)).value < modulus := by
    rw [operands.rhs, limbs_kept _ _ _ (scalar_right_readable c i).extent (by rw [right_size]) rhs]
    rw [← operands.rhs]; exact right
  cases build with
  | mk fast =>
    letI : SqrtBuild := ⟨fast⟩
    cases fast
    · have loc : (poolArea base).base = multiplyAt base + BitVec.ofNat 64 BlsFpMul.Standard.x86ModulusOffset := by
        change BlsFpPow.X86_64.Standard.calleeBase false (powerAt base) + _ = _
        rw [show BlsFpPow.X86_64.Standard.calleeBase false (powerAt base) = multiplyAt base from power_product base]
      rw [loc] at same word
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at word
      refine ⟨reg.live, addr, same, word, ?_⟩
      simpa only [Crypto.BlsFpMul.X86_64.StandardCall.pack_words, adx_afterSave] using right'
    · have loc : (poolArea base).base = multiplyAt base + BitVec.ofNat 64 BlsFpMul.Standard.x86ADXModulusOffset := by
        change BlsFpPow.X86_64.Standard.calleeBase true (powerAt base) + _ = _
        rw [show BlsFpPow.X86_64.Standard.calleeBase true (powerAt base) = multiplyAt base from power_product base]
      rw [loc] at same word
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at word
      refine ⟨reg.live, addr, same, word, ?_⟩
      simpa only [Crypto.BlsFpMul.X86_64.ADX.pack_words, adx_afterSave] using right'

set_option maxHeartbeats 5000000 in
theorem multiply_run {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .multiply) (reg : Entered c i s entry) (ctx : Context c entry)
    (input : MulInputs build.adx entry (multiplyAt base)) :
    let out := execute (mulCode build.adx) entry
    ∃ (events : List Event) (answer : Words), LinkedReplay (family base) c.authority entry events out ∧
      ProductResult entry out answer ∧ events = mulObserve build.adx entry := by
  have operands := scalar_at reg (.inl kind)
  have dst : BlsFpMul.X86_64.StandardCall.resultRegion entry = slot c.cpu (destination i) := by
    unfold BlsFpMul.X86_64.StandardCall.resultRegion
    rw [operands.dst]
    rfl
  have disjoint : (BlsFpMul.X86_64.stackRegion entry).Disjoint (BlsFpMul.X86_64.StandardCall.resultRegion entry) := by
    rw [multiply_stack reg, dst]
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 952 + 64 ≤ 1016 + 48 * Fin.val (destination i); omega)
      (by have := (destination i).isLt; change 1016 + 48 * Fin.val (destination i) + 48 ≤ 1264; omega)
  have spill := mul_room reg
  have valid : (BlsFpMul.X86_64.StandardCall.resultRegion entry).Valid := dst.symm ▸ slot_valid c _
  have ret : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [scalar_return reg]; exact scalar_resume c i
  have grants := multiply_grants reg operands
  cases build with
  | mk fast =>
    letI : SqrtBuild := ⟨fast⟩
    cases fast with
    | false =>
      open Crypto.BlsFpMul.X86_64.StandardCall in
      exact by
        have input : Inputs entry (multiplyAt base) := input
        change ∃ events answer, LinkedReplay (family base) c.authority entry events
            (execute stagedCode entry) ∧ ProductResult entry (execute stagedCode entry) answer ∧
            events = observe stagedCode entry
        let words := accumWords (reducedState entry)
        have answer : NativeResult entry (execute stagedCode entry) words :=
          native_result entry (multiplyAt base) input spill valid disjoint ret
        obtain ⟨events, child⟩ := fragment_replay (off := 0) image_checked (by simpa using input.entry)
          (ctx.loaded .multiply) (c.codeRights .multiply) (call_grants input grants) answer.live
        refine ⟨events, words, lift_multiply child, ?_, child.observes⟩
        refine ⟨⟨?_, ?_, answer.returns, answer.stack, answer.rbp, answer.rbx, answer.live⟩, answer.r12, answer.r13, answer.r14⟩
        · exact answer.memory
        · simpa only [pack_words] using answer.value
    | true =>
      open Crypto.BlsFpMul.X86_64.ADX in
      exact by
        have input : Inputs entry (multiplyAt base) := input
        change ∃ events answer, LinkedReplay (family base) c.authority entry events
            (execute stagedCode entry) ∧ ProductResult entry (execute stagedCode entry) answer ∧
            events = observe stagedCode entry
        let words := accumWords (reducedState entry)
        have answer : NativeResult entry (execute stagedCode entry) words :=
          native_result entry (multiplyAt base) input spill valid disjoint ret
        obtain ⟨events, child⟩ := fragment_replay (off := 0) image_checked (by simpa using input.entry)
          (ctx.loaded .multiply) (c.codeRights .multiply) (call_grants input grants) answer.live
        refine ⟨events, words, lift_adx child, ?_, child.observes⟩
        refine ⟨⟨?_, ?_, answer.returns, answer.stack, answer.rbp, answer.rbx, answer.live⟩, answer.r12, answer.r13, answer.r14⟩
        · simpa only [adx_afterSave] using answer.memory
        · simpa only [pack_words, adx_afterSave] using answer.value

end Crypto.BlsFp2Sqrt.X86_64
