import Proofs.SHA512OneShot.ARM64CallerPadContents
import Proofs.SHA512OneShot.ARM64FinalCompressorAdmission

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.Reference.SHA512Digest (firstPadBlock)
open Crypto.SHA512Block.ARM64 (blockProgram hashAddress)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset codeLoaded_of_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedPath linkedInstruction)

abbrev Invocation.padded {base : Word} (call : Invocation base) :=
  padBlock (callerFinalizeStarted call.view call.message) ((BitVec.ofNat 64 call.message.bytes.size).toNat % 128)

private theorem leftFrame (sp width off : Word) (sum : width + off = 1040#64) :
    sp - width = sp - 1040#64 + off := by rw [← sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem padded_keepsImage {base : Word} (call : Invocation base) (p : Word)
    (inImage : call.memory.image.Contains p) :
    call.padded.mem.cells p = (callerFinalizeStarted call.view call.message).mem.cells p := by
  have geom := callerFinalizeSite call
  have finished := padBlock_result _ _ (callerPadInput call)
  apply finished.outside
  rw [geom.buffer, leftFrame _ 304#64 736#64 rfl, BitVec.add_assoc,
    show 736#64 + 72#64 = BitVec.ofNat 64 808 from rfl]
  exact frameOffset p _ 808 1040 128 (by decide) (by decide)
    (call.caller.memory.frame_outside (.inr (.inr inImage)))

private theorem callerFirstBlock {base : Word} (call : Invocation base) (long : 112 ≤ call.message.bytes.size % 128) :
    blockFromBytes call.padded.mem (call.padded.readReg64 .x21) = firstPadBlock call.message.bytes.data := by
  have geometry := callerFinalizeSite call
  have pad := padBlock_result _ _ (callerPadInput call)
  rw [pad.buffer, geometry.buffer]
  apply firstPad_fromOctets _ _ _ long
  · intro j inside
    rw [show call.padded.mem.read8 (call.view.sp - 304#64 + 72#64 + BitVec.ofNat 64 j) = _ from
      by simpa only [geometry.buffer] using pad.message j ((callerLengthFit call).symm ▸ inside)]
    exact callerFinalizeTail call j inside
  · have marker := pad.marker
    rw [geometry.buffer] at marker
    simpa only [Invocation.padded, callerLengthFit call] using marker
  · intro j after bound
    have zero := pad.zeros j ((callerLengthFit call).symm ▸ after) bound
    rwa [geometry.buffer] at zero

private theorem extraSite {base : Word} (call : Invocation base)
    (present : 112 ≤ (BitVec.ofNat 64 call.message.bytes.size).toNat % 128) :
    FinalCompressionSite call (enterExtraBlock call.padded) (firstPadBlock call.message.bytes.data) := by
  let padded := call.padded
  let branch := decidePadding padded
  let entry := enterExtraBlock padded
  have site := callerFinalizeSite call
  have pad := padBlock_result _ _ (callerPadInput call)
  have chosen := padBranch_effect padded _ pad.storedCount
  have next := extraCall_effect branch
  have pc : padded.pc = base + 464#64 := by
    rw [show padded.pc = _ from pad.pc, site.pc, BitVec.add_assoc]; rfl
  have mem : entry.mem = padded.mem := next.memory.trans chosen.memory
  have input : entry.readReg64 .x1 = padded.readReg64 .x21 := next.source.trans chosen.buffer
  have original := callerLengthFit call
  have long : 112 ≤ call.message.bytes.size % 128 := original ▸ present
  refine ⟨?_, next.stack.trans (chosen.stack.trans (pad.stack.trans site.stack)),
    next.hash.trans (chosen.context.trans (pad.context.trans site.context)), input.trans (pad.buffer.trans site.buffer),
    next.count, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show entry.pc = _ from next.cursor, show branch.pc = _ from chosen.pc,
      if_neg (Nat.not_lt_of_ge present), pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro off fits
    rw [mem]
    exact pad.canRead _ _ (finalStarted_keepsRead call _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) off 8 fits))
  · intro off fits
    rw [mem, pad.canWrite]
    exact finalStarted_keepsWrite call _ _ (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) off 8 fits)
  · intro i
    rw [mem, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add]
    exact pad.canRead _ _ (finalStarted_keepsRead call _ _ (call.spanRead _ call.caller.memory.imageValid
      (fun _ h => .inr (.inr (.inr h))) _ 8 (by
        change 1552 + 8 * i.val + 8 ≤ 2256
        have := i.isLt
        omega)))
  · intro i
    rw [mem, ← callerFinalConstants call i]
    apply read64_eq_of_cells
    intro j
    apply padded_keepsImage call
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.imageValid _
      (by change 1552 + (8 * i.val + j.val) < 2256; have := i.isLt; have := j.isLt; omega)
  · rw [mem, input]; exact callerFirstBlock call long

set_option maxRecDepth 8192 in
theorem callerExtraText {base : Word} (call : Invocation base) :
    (blockProgram (base + 624#64)).CodeLoaded (enterExtraBlock call.padded).mem := by
  let program := blockProgram (base + 624#64)
  have size : program.code.length = 924 := by
    change (blockProgram 0#64).code.length = 924
    decide +kernel
  have pad := padBlock_result _ _ (callerPadInput call)
  have selected := padBranch_effect call.padded _ pad.storedCount
  have next := extraCall_effect (decidePadding call.padded)
  rw [show (enterExtraBlock call.padded).mem = _ from next.memory, show (decidePadding call.padded).mem = _ from selected.memory]
  apply codeLoaded_of_cells (callerCompressorMemory call).text
  intro i fits
  let p := program.base + BitVec.ofNat 64 i
  have image : call.memory.image.Contains p := by
    change call.memory.image.Contains (base + 624#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 624 = 624#64 from rfl, ← BitVec.ofNat_add]
    rw [size] at fits
    exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by change 624 + i < 2256; omega)
  have outside := call.caller.memory.frame_outside (.inr (.inr image))
  refine (padded_keepsImage call p image).trans ((finalStarted_keepsCell call p ?_).trans
    (callerUpdateBodyOutside call p outside))
  rw [(callerFinalizeSite call).entryStack, BitVec.sub_sub, show 304#64 + 96#64 = 400#64 from rfl,
    leftFrame _ 400#64 640#64 rfl]
  exact frameOffset p _ 640 1040 96 (by decide) (by decide) outside

set_option maxRecDepth 8192 in
theorem callerExtraPath {base : Word} (call : Invocation base)
    (present : 112 ≤ (BitVec.ofNat 64 call.message.bytes.size).toNat % 128) :
    LinkedPath (enterExtraBlock call.padded) (returnExtraBlock call.padded) := by
  let entry := enterExtraBlock call.padded
  let block := firstPadBlock call.message.bytes.data
  have place := extraSite call present
  have ready := finalCompressor_loopAdmission place
  have pad := padBlock_result _ _ (callerPadInput call)
  have selected := padBranch_effect call.padded _ pad.storedCount
  have alive : entry.status = .Running := selected.status.trans (pad.status.trans (callerFinalizeSite call).live)
  have text := callerExtraText call
  obtain ⟨_, _, execution, _, forms, _⟩ := runCompressor_tracePublic [block] [block] rfl (by change 1 < 2^64; decide)
    ready ready place.pc place.pc text text alive alive ⟨rfl, rfl, rfl, rfl⟩ rfl place.count place.count
  apply LinkedPath.from execution
  apply List.all_eq_true.mpr
  intro i member
  simp [linkedInstruction, List.all_eq_true.mp forms i member]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerPrepareLength {base : Word} (call : Invocation base) :
    PrepareLengthInput call.padded (BitVec.ofNat 64 call.message.bytes.size) (firstPadBlock call.message.bytes.data) := by
  let pad := call.padded
  let block := firstPadBlock call.message.bytes.data
  let count := BitVec.ofNat 64 call.message.bytes.size
  have site := callerFinalizeSite call
  have formed := padBlock_result _ _ (callerPadInput call)
  have choice := padBranch_effect pad count formed.storedCount
  have extra := extraCall_effect (decidePadding pad)
  have buffer : pad.readReg64 .x21 = call.memory.frame.base + BitVec.ofNat 64 808 := by
    rw [formed.buffer, site.buffer, leftFrame _ 304#64 736#64 rfl, BitVec.add_assoc]
    rfl
  refine ⟨formed.storedCount, ?_, fun long => finalCompressor_loopAdmission (extraSite call long), ?_⟩
  · rw [formed.buffer, formed.context, site.buffer, site.context]
  · intro long i
    have place := extraSite call long
    have result := runCompressor_result [block] (enterExtraBlock pad) (finalCompressor_loopAdmission place) place.count
    have retained : (returnExtraBlock pad).readReg64 .x21 = (enterExtraBlock pad).readReg64 .x21 :=
      result.registers.regs 21 (by decide)
    have cleared (u : Arm64.State) : (runDecoded clearIndex u).readReg64 .x21 = u.readReg64 .x21 := rfl
    have reg : (clearAfterExtra pad).readReg64 .x21 = pad.readReg64 .x21 :=
      (cleared (returnExtraBlock pad)).trans (retained.trans (extra.buffer.trans choice.buffer))
    have clearedMemory (u : Arm64.State) : (runDecoded clearIndex u).mem = u.mem := rfl
    have same : (clearAfterExtra pad).mem = (returnExtraBlock pad).mem := clearedMemory (returnExtraBlock pad)
    obtain ⟨_, path⟩ := callerExtraPath call long
    rw [reg, same, buffer, BitVec.add_assoc, ← BitVec.ofNat_add]
    change (returnExtraBlock pad).mem.canWrite (call.memory.frame.base + BitVec.ofNat 64 (808 + 8 * i.val)) 8 = true
    exact path.keepsWritable (call.memory.frame.base + BitVec.ofNat 64 (808 + 8 * i.val)) 8
      (place.frameWrite (808 + 8 * i.val) (by have := i.isLt; omega))

end Crypto.SHA512OneShot.ARM64
