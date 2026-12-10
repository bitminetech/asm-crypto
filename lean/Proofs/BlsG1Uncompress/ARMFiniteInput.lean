import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsG1Uncompress.ARMHeaderBranches

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset caller_region_read
  caller_region_write cells_write8_outside runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.HMACSHA256.ARM64 (frameMem)

private theorem copy_decodes : Checked 0xd4 (slice 0xd4 0xf4) := by decide +kernel
private theorem mask_decodes : Checked 0xf4 maskInput := by decide +kernel

private theorem masked_address {origin s : State} (stack : s.sp = workingStack origin) :
    maskedAddress s = (rhsArea origin).base := by
  rw [maskedAddress, stack, rhs_base]
  rfl

private theorem local_input_disjoint {base : Address} (c : Invocation base) :
    (rhsArea c.cpu).Disjoint (input c.cpu) :=
  fun p both => c.separated p (.inr (local_inside c 1280 48 (by decide) both.1)) (.inl both.2)

private theorem prepare_copy {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0xd4) (ctx : Context base c.cpu s) :
    CopyReady s (s.readReg64 .x19) (maskedAddress s) 3 := by
  have fromArea : copiedRegion (s.readReg64 .x19) (2 * 3) = input c.cpu := by
    change (⟨s.readReg64 .x19, 48⟩ : Region) = _
    rw [cur.inputPointer]
    rfl
  have toArea : copiedRegion (maskedAddress s) (2 * 3) = rhsArea c.cpu := by
    change (⟨maskedAddress s, 48⟩ : Region) = _
    rw [masked_address cur.stack]
    rfl
  refine ⟨fromArea.symm ▸ c.inputValid, toArea.symm ▸ local_valid c 1280 48 (by decide), ?_, ?_, ?_⟩
  · rw [fromArea, toArea]
    exact local_input_disjoint c
  · intro i
    rw [cur.inputPointer]
    exact caller_region_read s.mem _ c.inputValid (fun p h => ctx.read p (c.readInput p h)) _ _
      (by change 8 * i.val + 8 ≤ 48; have bound := i.isLt; omega)
  · intro i
    rw [masked_address cur.stack]
    exact caller_region_write s.mem _ (local_valid c 1280 48 (by decide))
      (fun p h => ctx.write p (c.writeFrame p (local_inside c 1280 48 (by decide) h))) _ _
      (by change 8 * i.val + 8 ≤ 48; have bound := i.isLt; omega)

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

structure PreparedInput (base : Address) (origin start out : State) : Prop where
  cursor : Cursor base origin out CallSite.parse.start
  context : Context base origin out
  bytes : (readWords out.mem (rhsArea origin).base).bytes =
    (inputBytes origin).set 0 ((inputBytes origin)[0] &&& 0x1f)
  preserved : ∀ p, ¬(rhsArea origin).Contains p → out.mem.cells p = start.mem.cells p

def prepareEncodingEvents (base : Address) (s : State) : List InstructionObservation :=
  copyEncodingEvents (base + 0xd4) (workingStack s) (input s).base ++
    maskEncodingEvents (base + 0xf4) (workingStack s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
theorem prepare_input_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0xd4) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (prepareEncodingEvents base c.cpu) out ∧
      PreparedInput base c.cpu s out := by
  let copied := runDecoded (slice 0xd4 0xf4) s
  let masked := runDecoded maskInput copied
  have ready := prepare_copy c cur ctx
  have copy := copy_input s ready
  have loaded := ctx.loaded .wrapper
  obtain ⟨copyEvents, copyReplay, first⟩ := wrapper_segment copy_decodes cur.pc loaded (copy.live.trans cur.live)
  have copyStack : copied.sp = workingStack c.cpu := copy.stack.trans cur.stack
  have destination : copiedRegion (maskedAddress s) (2 * 3) = rhsArea c.cpu := by
    change (⟨maskedAddress s, 48⟩ : Region) = _
    rw [masked_address cur.stack]
    rfl
  have atStart : (rhsArea c.cpu).Contains (rhsArea c.cpu).base := by
    have fits : 0 < (rhsArea c.cpu).bytes := by change 0 < 48; decide
    simpa only [BitVec.add_zero] using
      caller_region_contains_offset (rhsArea c.cpu) (local_valid c 1280 48 (by decide)) 0 fits
  have inFrame := local_inside c 1280 48 (by decide) atStart
  have alignment : copied.spAligned = true := by
    change (copied.sp &&& 15#64 == 0#64) = true
    rw [copyStack, working_aligned c]
    rfl
  have atDestination (p : Address) (held : (copiedRegion (maskedAddress s) (2 * 3)).Contains p) :
      (rhsArea c.cpu).Contains p := destination ▸ held
  have mask := mask_effect copied alignment
    (by
      rw [masked_address copyStack]
      exact Crypto.BlsFp2Inverse.ARM64.keeps_read first _ 1 (ctx.read _ (c.readFrame _ inFrame)))
    (by
      rw [masked_address copyStack]
      exact Crypto.BlsFp2Inverse.ARM64.keeps_write first _ 1 (ctx.write _ (c.writeFrame _ inFrame)))
  have copyPC : copied.pc = base + BitVec.ofNat 64 0xf4 := by
    rw [copy.pc, cur.pc, BitVec.add_assoc]
    rfl
  obtain ⟨maskEvents, maskReplay, second⟩ := wrapper_segment mask_decodes copyPC (first.keeps_code loaded)
    (mask.live.trans (copy.live.trans cur.live))
  have copiedTrace : copyEvents = copyEncodingEvents (base + 0xd4) (workingStack c.cpu) (input c.cpu).base := by
    rw [Crypto.BlsG2Neg.ARM64.replay_observes copyReplay, input_copy_events s ready, cur.pc, cur.stack, cur.inputPointer]
    rfl
  have maskedTrace : maskEvents = maskEncodingEvents (base + 0xf4) (workingStack c.cpu) := by
    rw [Crypto.BlsG2Neg.ARM64.replay_observes maskReplay, mask.observations, copyPC, copyStack]
    rfl
  have pair : LinkedExecution (imageAt base) s (prepareEncodingEvents base c.cpu) masked :=
    (copiedTrace ▸ first).append (maskedTrace ▸ second)
  have preserve (p : Address) (away : ¬(rhsArea c.cpu).Contains p) : masked.mem.cells p = s.mem.cells p := by
    rw [mask.memory]
    refine (cells_write8_outside _ _ _ _ ?_).trans (copy.outside p (fun hit => away (atDestination p hit)))
    rw [masked_address copyStack]
    intro equal
    exact away (equal ▸ atStart)
  have finalCtx := ctx.advance pair (fun p held =>
      preserve p (fun h => local_input_disjoint c p ⟨h, held⟩))
    (fun p ⟨kind, held⟩ => preserve p (fun h => c.separated p
      (.inr (local_inside c 1280 48 (by decide) h)) (.inr (.inr ⟨kind, held⟩))))
  have regs := decoded_register_frame keepPointers (slice 0xd4 0xf4) s (by decide +kernel)
  have endPC : masked.pc = base + BitVec.ofNat 64 CallSite.parse.start := by
    rw [mask.pc, copyPC, BitVec.add_assoc]
    rfl
  refine ⟨masked, pair, ⟨⟨endPC, mask.stack.trans copyStack, ?_, ?_, ?_,
    mask.live.trans (copy.live.trans cur.live)⟩, finalCtx, ?_, preserve⟩⟩
  · exact mask.input.trans ((regs.regs 19 (by decide)).trans cur.inputPointer)
  · exact mask.output.trans ((regs.regs 20 (by decide)).trans cur.outputPointer)
  · exact mask.header.trans ((regs.regs 21 (by decide)).trans cur.header)
  · have wire := words_of_same_cells (input c.cpu) c.inputValid (Nat.le_refl 48) ctx.keepsInput
    rw [mask.memory, masked_address copyStack, copy.memory, masked_address cur.stack, cur.inputPointer,
      masked_input, wire]
    rfl

theorem prepare_input {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0xd4) (ctx : Context base c.cpu s) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ PreparedInput base c.cpu s out := by
  obtain ⟨out, path, result⟩ := prepare_input_traced c cur ctx
  exact ⟨out, _, path, result⟩

end Crypto.BlsG1Uncompress.ARM64
