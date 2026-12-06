import Proofs.SHA512OneShot.ARM64CallerPreparedLength
import Proofs.SHA512OneShot.LengthOctets
import Proofs.SHA512Block.ARM64OneBlockReplay

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.SHA512Block.ARM64 (blockProgram seedCall_effect OneBlockInput DigestOutputGrant oneBlock_replays digestInitialize)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (runDecoded codeLoaded_of_cells caller_region_contains_offset caller_outside_delta read8_of_cell
  canRead_write64 canWrite_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay linkedInstruction)
open EthLib.Base.ByteOrder (toBE)

abbrev Invocation.lastEntry {base : Word} (call : Invocation base) := enterLastBlock call.preparedLength

theorem nativeLengthMemory {base : Word} (call : Invocation base) :
    call.lastEntry.mem = encodedLengthMemory call.preparedLength.mem
      (call.preparedLength.readReg64 .x21 + 112#64) (BitVec.ofNat 64 call.message.bytes.size) := by
  have ready := callerPreparedLength_site call
  have wr := length_effect call.preparedLength _ ready.grants
  have followed := seedCall_effect (writeLength call.preparedLength)
  rw [show call.lastEntry.mem = _ from followed.memory, show (writeLength call.preparedLength).mem = _ from wr.memory,
    encodedLengthMemory, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem lastBytes {base : Word} (call : Invocation base) :
    blockFromBytes call.lastEntry.mem (call.preparedLength.readReg64 .x21) = lastPadBlock call.message.bytes.data := by
  let t := call.preparedLength
  let s := call.padded
  let count := BitVec.ofNat 64 call.message.bytes.size
  let buf := call.view.sp - 304#64 + 72#64
  have site := callerPreparedLength_site call
  have formed := padBlock_result _ _ (callerPadInput call)
  have final := callerFinalizeSite call
  have memory := callerPreparedLength_memory call
  have padBuf : s.readReg64 .x21 = buf := formed.buffer.trans final.buffer
  have fit : count.toNat = call.message.bytes.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.caller.memory.countFits)
  have prefixByte (j : Nat) (fits : j < 112) :
      call.lastEntry.mem.read8 (t.readReg64 .x21 + BitVec.ofNat 64 j) =
        t.mem.read8 (t.readReg64 .x21 + BitVec.ofNat 64 j) := by
    apply read8_of_cell
    rw [nativeLengthMemory]
    apply encodedLength_outside
    rw [← BitVec.sub_sub, BitVec.add_comm (t.readReg64 .x21), BitVec.add_sub_cancel]
    exact (show ∀ j : Fin 112, 16 ≤ (BitVec.ofNat 64 j.val - 112#64).toNat by decide +kernel) ⟨j, fits⟩
  change blockFromBytes call.lastEntry.mem (t.readReg64 .x21) = _
  apply lastPad_fromOctets
  · intro short
    have route := memory.short ((callerLengthFit call).symm ▸ short)
    refine ⟨?_, ?_, ?_⟩
    · intro j inside
      rw [prefixByte j (inside.trans short), show t.mem = s.mem from route, show t.readReg64 .x21 = buf from site.buffer]
      have prior := formed.message j ((callerLengthFit call).symm ▸ inside)
      rw [final.buffer] at prior
      rw [show s.mem.read8 (buf + BitVec.ofNat 64 j) = _ from prior]
      exact callerFinalizeTail call j inside
    · rw [prefixByte _ short, show t.mem = s.mem from route, show t.readReg64 .x21 = buf from site.buffer]
      have prior := formed.marker
      rw [final.buffer] at prior
      change (padBlock (callerFinalizeStarted call.view call.message) (count.toNat % 128)).mem.read8
        (buf + BitVec.ofNat 64 (call.message.bytes.size % 128)) = 128#8
      rw [show count.toNat % 128 = _ from callerLengthFit call]
      rwa [fit] at prior
    · intro j beyond fits
      have prior := formed.zeros j ((callerLengthFit call).symm ▸ beyond) (fits.trans (by decide))
      rw [prefixByte j fits, show t.mem = s.mem from route, show t.readReg64 .x21 = buf from site.buffer]
      rwa [final.buffer] at prior
  · intro long j fits
    rw [prefixByte j fits, show t.readReg64 .x21 = buf from site.buffer, ← padBuf]
    exact memory.zeros ((callerLengthFit call).symm ▸ long) j fits
  · intro i
    rw [nativeLengthMemory, BitVec.ofNat_add, ← BitVec.add_assoc]
    have octet := encodedLength_bytes t.mem (t.readReg64 .x21 + 112#64) count i
    rw [fit] at octet
    exact (congrArg UInt8.ofBitVec octet).trans (UInt8.ofBitVec_toBitVec _)

private theorem frameAddress (sp width off : Word) (sum : width + off = 1040#64) :
    sp - width = sp - 1040#64 + off := by rw [← sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem last_keepsImage {base : Word} (call : Invocation base) (p : Word) (inImage : call.memory.image.Contains p) :
    call.lastEntry.mem.cells p = call.padded.mem.cells p := by
  let t := call.preparedLength
  let s := call.padded
  let count := BitVec.ofNat 64 call.message.bytes.size
  have final := callerFinalizeSite call
  have pad := padBlock_result _ _ (callerPadInput call)
  have short := prepareLength_result s count (firstPadBlock call.message.bytes.data) (callerPrepareLength call)
  have site := callerPreparedLength_site call
  have outside := call.caller.memory.frame_outside (.inr (.inr inImage))
  rw [nativeLengthMemory]
  apply Eq.trans (encodedLength_outside _ _ _ _ ?_)
  · apply short.outside
    · intro _
      rw [show s.sp = _ from pad.stack, final.stack, BitVec.sub_sub, show 400#64 + 640#64 = 1040#64 from rfl]
      exact (by decide : 640 ≤ 1040).trans outside
    · rw [show s.readReg64 .x19 = _ from pad.context, final.context, frameAddress _ 304#64 736#64 rfl]
      exact frameOffset p _ 736 1040 64 (by decide) (by decide) outside
    · rw [show s.readReg64 .x21 = _ from pad.buffer, final.buffer, frameAddress _ 304#64 736#64 rfl, BitVec.add_assoc]
      exact frameOffset p _ 808 1040 112 (by decide) (by decide) outside
  · rw [site.buffer, frameAddress _ 304#64 736#64 rfl, BitVec.add_assoc, BitVec.add_assoc]
    exact frameOffset p _ 920 1040 16 (by decide) (by decide) outside

theorem lastEntry_keepsRead {base : Word} (call : Invocation base) (p : Word) (n : Nat)
    (before : call.view.mem.canRead p n = true) : call.lastEntry.mem.canRead p n = true := by
  have pad := padBlock_result _ _ (callerPadInput call)
  rw [nativeLengthMemory, encodedLengthMemory]
  exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ ((callerPreparedLength_memory call).canRead p n
    (pad.canRead p n (finalStarted_keepsRead call p n before))))

theorem lastEntry_keepsWrite {base : Word} (call : Invocation base) (p : Word) (n : Nat)
    (before : call.view.mem.canWrite p n = true) : call.lastEntry.mem.canWrite p n = true := by
  have pad := padBlock_result _ _ (callerPadInput call)
  rw [nativeLengthMemory, encodedLengthMemory, canWrite_write64, canWrite_write64]
  apply (callerPreparedLength_memory call).canWrite
  rw [pad.canWrite]
  exact finalStarted_keepsWrite call _ _ before

set_option maxRecDepth 8192 in
theorem callerLastSite {base : Word} (call : Invocation base) :
    FinalCompressionSite call call.lastEntry (lastPadBlock call.message.bytes.data) := by
  let t := call.preparedLength
  let written := writeLength t
  have site := callerPreparedLength_site call
  have wr := length_effect t _ site.grants
  have next := seedCall_effect written
  have source : call.lastEntry.readReg64 .x1 = t.readReg64 .x21 := next.buffer.trans wr.buffer
  refine ⟨?_, next.stack.trans (wr.stack.trans site.stack), next.context.trans (wr.context.trans site.context),
    source.trans site.buffer, next.blocks, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show call.lastEntry.pc = _ from next.pc, show written.pc = _ from wr.pc, site.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro off enough
    exact lastEntry_keepsRead call _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) off 8 enough)
  · intro off enough
    exact lastEntry_keepsWrite call _ _ (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) off 8 enough)
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add]
    exact lastEntry_keepsRead call _ _ (call.spanRead _ call.caller.memory.imageValid (fun _ h => .inr (.inr (.inr h))) _ 8
      (by change 1552 + 8 * i.val + 8 ≤ 2256; have := i.isLt; omega))
  · intro i
    rw [← callerFinalConstants call i]
    apply read64_eq_of_cells
    intro j
    let p := base + 1552#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have image : call.memory.image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.caller.memory.imageValid _
        (by change 1552 + (8 * i.val + j.val) < 2256; have := i.isLt; have := j.isLt; omega)
    exact (last_keepsImage call p image).trans (padded_keepsImage call p image)
  · rw [source]
    exact lastBytes call

set_option maxRecDepth 8192 in
theorem callerLastPath {base : Word} (call : Invocation base) :
    LinkedPath call.lastEntry (returnLastBlock call.preparedLength) := by
  let program := blockProgram (base + 624#64)
  have size : program.code.length = 924 := by
    change (blockProgram 0#64).code.length = 924
    decide +kernel
  have pad := padBlock_result _ _ (callerPadInput call)
  have selected := padBranch_effect call.padded _ pad.storedCount
  have extra := extraCall_effect (decidePadding call.padded)
  have text : program.CodeLoaded call.padded.mem := by
    have full := callerExtraText call
    rw [show (enterExtraBlock call.padded).mem = _ from extra.memory,
      show (decidePadding call.padded).mem = _ from selected.memory] at full
    exact full
  have bodyText : program.CodeLoaded call.lastEntry.mem := by
    apply codeLoaded_of_cells text
    intro i fits
    apply last_keepsImage call
    change call.memory.image.Contains (base + 624#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 624 = 624#64 from rfl, ← BitVec.ofNat_add]
    rw [size] at fits
    exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by change 624 + i < 2256; omega)
  have site := callerLastSite call
  have ready := callerPreparedLength_site call
  have wr := length_effect call.preparedLength _ ready.grants
  have followed := seedCall_effect (writeLength call.preparedLength)
  have live : call.lastEntry.status = .Running := followed.status.trans
    (wr.status.trans ((callerPreparedLength_memory call).status.trans (pad.status.trans (callerFinalizeSite call).live)))
  obtain ⟨⟨_, _, execution, forms⟩, _⟩ :=
    oneBlock_replays _ _ (finalCompressor_admission site).1 site.pc bodyText live
  apply LinkedPath.from execution
  apply List.all_eq_true.mpr
  intro i member
  simp [linkedInstruction, List.all_eq_true.mp forms i member]

set_option maxRecDepth 8192 in
theorem callerDigestInput {base : Word} (call : Invocation base) :
    FinalDigestInput call.preparedLength (BitVec.ofNat 64 call.message.bytes.size) (lastPadBlock call.message.bytes.data) := by
  let t := call.preparedLength
  let done := returnLastBlock t
  let start := digestStart t
  have stage := callerPreparedLength_site call
  have input := finalCompressor_admission (callerLastSite call)
  have native := Crypto.SHA512Block.ARM64.runOneBlock_result call.lastEntry input.1
  have wr := length_effect t _ stage.grants
  have args := seedCall_effect (writeLength t)
  have kept (u : Arm64.State) : (runDecoded digestInitialize u).readReg64 .x19 = u.readReg64 .x19 ∧
      (runDecoded digestInitialize u).readReg64 .x20 = u.readReg64 .x20 ∧
      (runDecoded digestInitialize u).mem = u.mem ∧ (runDecoded digestInitialize u).readReg64 .x10 = 0#64 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have across (u : Arm64.State) : (runDecoded Crypto.SHA512Block.ARM64.seedCallCode u).readReg64 .x19 = u.readReg64 .x19 ∧
      (runDecoded Crypto.SHA512Block.ARM64.seedCallCode u).readReg64 .x20 = u.readReg64 .x20 := ⟨rfl, rfl⟩
  have ctx : start.readReg64 .x19 = call.view.sp - 304#64 :=
    (kept done).1.trans ((native.kept.regs 19 (by decide)).trans
      ((across (writeLength t)).1.trans (wr.context.trans stage.context)))
  have dst : start.readReg64 .x20 = call.view.readReg64 .x1 :=
    (kept done).2.1.trans ((native.kept.regs 20 (by decide)).trans
      ((across (writeLength t)).2.trans (wr.output.trans stage.output)))
  have mem : start.mem = done.mem := (kept done).2.2.1
  obtain ⟨_, path⟩ := callerLastPath call
  refine ⟨stage.grants, input.1, input.2, ⟨(kept done).2.2.2, ?_, ?_, ?_⟩⟩
  · intro i
    rw [show (digestStart t).mem = _ from mem, show (digestStart t).readReg64 .x19 = _ from ctx,
      frameAddress _ 304#64 736#64 rfl, BitVec.add_assoc, wordOffset,
      ← show BitVec.ofNat 64 736 = 736#64 from rfl, ← BitVec.ofNat_add]
    exact path.keepsReadable _ _ (lastEntry_keepsRead call _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) _ 8 (by change 736 + 8 * i.val + 8 ≤ 1040; have := i.isLt; omega)))
  · intro i
    rw [show (digestStart t).mem = _ from mem, show (digestStart t).readReg64 .x20 = _ from dst]
    exact path.keepsWritable _ _ (lastEntry_keepsWrite call _ _ (call.spanWrite _ call.caller.memory.digestValid
      (fun _ h => .inl h) _ 8 (by change 8 * i.val + 8 ≤ 64; have := i.isLt; omega)))
  · intro i j
    rw [show (digestStart t).readReg64 .x19 = _ from ctx, show (digestStart t).readReg64 .x20 = _ from dst]
    apply caller_outside_delta call.memory.digest call.caller.memory.digestValid
    intro clash
    apply call.caller.memory.digestFrame _ ⟨clash, ?_⟩
    rw [frameAddress _ 304#64 736#64 rfl, BitVec.add_assoc, BitVec.add_assoc, wordOffset,
      ← show BitVec.ofNat 64 736 = 736#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.frameValid _
      (by change 736 + (8 * i.val + j.val) < 1040; have := i.isLt; have := j.isLt; omega)

end Crypto.SHA512OneShot.ARM64
