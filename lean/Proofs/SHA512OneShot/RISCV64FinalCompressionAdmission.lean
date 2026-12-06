import Proofs.SHA512OneShot.RISCV64FinalFromCaller

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute reservedStack)
open Crypto.SHA512Block.RISCV64 (localBase outsideFrame seedBuffer wordOffset messageWord enterSeedCompressor_effect
  DigestDisjoint digestReset hashSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Block roundConstant)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock tailCount)

private theorem frameAt (q : Addr) (a b : Nat) (bound : a + b < 2^64) :
    (q + BitVec.ofNat 64 a + BitVec.ofNat 64 b - q).toNat = a + b := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem bufferApart (base : Addr) (i : Nat) (fits : i < 128) :
    64 ≤ (base + 936#64 + BitVec.ofNat 64 i - (base + 864#64)).toNat := by
  have a : base + 936#64 = base + 864#64 + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [a, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add, address_delta,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem tableImage {base : Addr} (call : Invocation base) (i : Nat) (bound : i < 640) :
    (callMemory base call.cpu call.extent).image.Contains (base + 2240#64 + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2240 = 2240#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by change 2240 + i < 2944; omega)

private theorem tableOutside {base : Addr} (call : Invocation base) (i : Nat) (bound : i < 640) :
    1184 ≤ (base + 2240#64 + BitVec.ofNat 64 i - call.floor).toNat :=
  call.caller.memory.frame_outside (.inr (.inr (tableImage call i bound)))

private theorem linkEven {base : Addr} (call : Invocation base) (rv : CPU) (offset : Nat)
    (fit : offset < 2^64) (even : offset % 2 = 0) (link : rv.reg 1#5 = base + BitVec.ofNat 64 offset) :
    (rv.reg 1#5).toNat % 2 = 0 := by
  rw [link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have align := call.caller.imageAligned
  omega

set_option maxRecDepth 8192 in
private theorem paddedCompression {base : Addr} (call : Invocation base) (s : CPU) (block : Block)
    (stack : s.reg 2#5 = call.floor + 752#64)
    (hash : s.reg 10#5 = call.floor + 864#64)
    (buffer : s.reg 11#5 = call.floor + 936#64)
    (pc : s.pc = base + 704#64) (one : s.reg 12#5 = 1#64)
    (even : (s.reg 1#5).toNat % 2 = 0)
    (unchanged : ∀ i < 640, s.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) =
      call.view.mem.cells (base + 2240#64 + BitVec.ofNat 64 i))
    (words : ∀ i : Fin 16, messageWord s.mem (s.reg 11#5) i.val = block.get i) :
    CompressorInput s [block] := by
  have bottom : localBase s = call.floor := by
    rw [localBase, reservedStack, stack]
    exact BitVec.add_sub_cancel _ _
  have table : s.pc + 0x600#64 = base + 2240#64 := by rw [pc, BitVec.add_assoc]; rfl
  have source (i : Fin ([block] : List Block).length) : sourceAt s i.val = s.reg 11#5 := by
    have zero : i.val = 0 := by have one : i.val < 1 := i.isLt; omega
    simp [sourceAt, zero]
  refine ⟨by change 1 < 2^64; decide, List.cons_ne_nil _ _, one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, even⟩
  · intro j bound
    rw [outsideFrame, bottom, hash, frameAt _ 864 j (by omega)]
    omega
  · intro j bound
    rw [outsideFrame, bottom, table]
    exact (by decide : 752 ≤ 1184).trans (tableOutside call j bound)
  · intro j bound
    rw [hash, table]
    exact frameOffset _ _ 864 1184 64 (by decide) (by decide) (tableOutside call j bound)
  · intro i
    rw [table, ← show call.view.mem.read64 (base + 2240#64 + wordOffset i.val) = roundConstant i from
      (Crypto.Keccak256.logical_read64 _ _ _ _).trans (call.caller.code.constants i)]
    apply read64_eq_of_cells
    intro j
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged _ (by have := i.isLt; have := j.isLt; omega)
  · intro i j bound
    rw [outsideFrame, bottom, source, buffer, frameAt _ 936 j (by omega)]
    omega
  · intro i j bound
    rw [source, buffer, hash]
    exact bufferApart _ j bound
  · intro i j
    rw [source]
    rw [show ([block] : List Block).get i = block by
      have zero : i.val = 0 := by have one : i.val < 1 := i.isLt; omega
      change ([block] : List Block)[i.val] = block
      simp [zero]]
    exact words j

structure FinalCompressorsReady {base : Addr} (call : Invocation base) : Prop where
  first : 112 ≤ call.message.bytes.size % 128 →
    CompressorInput (padExtraEntry (padBlock call.finalEntered (call.message.bytes.size % 128)))
      [firstPadBlock call.message.bytes.data]
  last : CompressorInput (digestCall (finalLengthEntry call.finalEntered (call.message.bytes.size % 128)))
    [lastPadBlock call.message.bytes.data]
  firstBase : localBase (padExtraEntry (padBlock call.finalEntered (call.message.bytes.size % 128))) = call.floor
  lastBase : localBase (digestCall (finalLengthEntry call.finalEntered (call.message.bytes.size % 128))) = call.floor
  lastHash : (digestCall (finalLengthEntry call.finalEntered (call.message.bytes.size % 128))).reg 8#5 = call.floor + 864#64
  lastDest : (digestCall (finalLengthEntry call.finalEntered (call.message.bytes.size % 128))).reg 9#5 = call.view.reg 11#5
  stored : (finalLengthEntry call.finalEntered (call.message.bytes.size % 128)).mem.read64
    ((finalLengthEntry call.finalEntered (call.message.bytes.size % 128)).reg 8#5 + 64#64) =
      BitVec.ofNat 64 call.message.bytes.size

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem finalCompressorsFromCaller {base : Addr} (call : Invocation base) : FinalCompressorsReady call := by
  let s := call.finalEntered
  let count := BitVec.ofNat 64 call.message.bytes.size
  let rest := call.message.bytes.size % 128
  let padded := padBlock s rest
  let branch := padDecision padded
  let extra := padExtraEntry padded
  let length := finalLengthEntry s rest
  let written := writeEncodedLength length
  let finish := digestCall length
  let first := firstPadBlock call.message.bytes.data
  let last := lastPadBlock call.message.bytes.data
  have view := finalEntryGeometry call
  have size : count.toNat = call.message.bytes.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.caller.memory.countFits)
  have tail : count.toNat % 128 = rest := congrArg (· % 128) size
  have front := padBlock_effect s count view.data.length
  have exactCount := padBlock_preservesCount s count view.data.length
  rw [tail] at front exactCount
  have finalCount : padded.mem.read64 (padded.reg 8#5 + 64#64) = count := exactCount
  have route := paddingDecision_effect padded count finalCount
  have extraCall := extraBlockCall_effect branch
  have extraSP : extra.reg 2#5 = call.floor + 752#64 := extraCall.stack.trans (route.stack.trans (front.stack.trans view.sp))
  have extraFrame : localBase extra = call.floor := by
    rw [localBase, reservedStack, extraSP]
    exact BitVec.add_sub_cancel _ _
  have paddedCtx : padded.reg 8#5 = call.floor + 864#64 := front.context.trans view.context
  have paddedBuffer : padded.reg 18#5 = call.floor + 936#64 := front.buffer.trans view.buffer
  have sep (i : Nat) (fits : i < 640) :
      padded.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) =
        call.view.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) := by
    let p := base + 2240#64 + BitVec.ofNat 64 i
    have out := tableOutside call i fits
    have apart : 128 ≤ (p - seedBuffer s).toNat := by
      rw [show seedBuffer s = _ from view.buffer]
      exact frameOffset _ _ 936 1184 128 (by decide) (by decide) out
    exact (front.outside p apart).trans (view.outside p out)
  have opt : ∀ long : 112 ≤ rest, CompressorInput extra [first] := by
    intro long
    have test : ¬ (count &&& 127#64) < 112#64 := by
      rw [BitVec.lt_def, tailCount, tail]
      exact Nat.not_lt_of_ge long
    have delta : branch.pc = base + 478#64 := by
      rw [show branch.pc = _ from route.cursor, if_neg test, show padded.pc = _ from front.cursor,
        show s.pc = _ from view.pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have pc : extra.pc = base + 704#64 := by
      rw [show extra.pc = _ from extraCall.cursor, delta, BitVec.add_assoc]
      rfl
    have link : extra.reg 1#5 = base + BitVec.ofNat 64 488 := by
      rw [show extra.reg 1#5 = _ from extraCall.link, delta, BitVec.add_assoc]
      rfl
    have cells (i : Nat) (fits : i < 640) :
        extra.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) =
          call.view.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) := by
      rw [show extra.mem = padded.mem from extraCall.memory.trans route.memory]
      exact sep i fits
    refine paddedCompression call extra first extraSP (extraCall.hash.trans (route.context.trans paddedCtx))
      (extraCall.input.trans (route.buffer.trans paddedBuffer)) pc extraCall.one
      (linkEven call extra 488 (by decide) (by decide) link) cells ?_
    intro j
    have initial := firstPadBlock_words s call.message.bytes.data count view.data.length size view.data.tail long j
    simpa only [tail] using initial
  have extraReady : 112 ≤ count.toNat % 128 →
      CompressorInput (padExtraEntry (padBlock s (count.toNat % 128))) [first] := by
    rw [tail]
    exact opt
  have frameCount (j : Fin 8) (long : 112 ≤ count.toNat % 128) :
      outsideFrame (padExtraEntry (padBlock s (count.toNat % 128))) (s.reg 10#5 + 64#64 + BitVec.ofNat 64 j.val) := by
    rw [tail, outsideFrame, show localBase extra = _ from extraFrame, show s.reg 10#5 = _ from view.context,
      BitVec.add_assoc call.floor, show 864#64 + 64#64 = 928#64 from rfl, frameAt _ 928 _ (by have := j.isLt; omega)]
    omega
  have stagedCount := prepFinalLength_preservesCount s count first view.data.length extraReady frameCount
  have stored : length.mem.read64 (length.reg 8#5 + 64#64) = count := by simpa only [tail] using stagedCount
  have shape := prepFinalLength_effect padded count finalCount first (by rw [tail]; exact opt)
  rw [tail] at shape
  have enc := writeEncodedLength_result length count stored
  have finalCall := enterSeedCompressor_effect written
  have pos : length.pc = base + 508#64 := by
    rw [show length.pc = _ from shape.cursor, show padded.pc = _ from front.cursor,
      show s.pc = _ from view.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have near : written.pc = base + 606#64 := by
    rw [show written.pc = _ from enc.cursor, pos, BitVec.add_assoc]
    rfl
  have pc : finish.pc = base + 704#64 := by
    rw [show finish.pc = _ from finalCall.pc, near, BitVec.add_assoc]
    rfl
  have link : finish.reg 1#5 = base + BitVec.ofNat 64 616 := by
    rw [show finish.reg 1#5 = _ from finalCall.returns, near, BitVec.add_assoc]
    rfl
  have mem (i : Nat) (fits : i < 640) :
      finish.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) =
        call.view.mem.cells (base + 2240#64 + BitVec.ofNat 64 i) := by
    let p := base + 2240#64 + BitVec.ofNat 64 i
    have away := tableOutside call i fits
    have buf : 112 ≤ (p - padded.reg 18#5).toNat := by
      rw [paddedBuffer]
      exact frameOffset _ _ 936 1184 112 (by decide) (by decide) away
    have ha : 64 ≤ (p - padded.reg 8#5).toNat := by
      rw [paddedCtx]
      exact frameOffset _ _ 864 1184 64 (by decide) (by decide) away
    have kept := prepFinalLength_outside padded count finalCount first (by rw [tail]; exact opt) p
      (by rw [tail, outsideFrame, show localBase extra = _ from extraFrame]; intro _; exact (by decide : 752 ≤ 1184).trans away) ha buf
    rw [tail] at kept
    have lenAway : 16 ≤ (p - (length.reg 18#5 + 112#64)).toNat := by
      rw [show length.reg 18#5 = _ from shape.buffer, paddedBuffer, BitVec.add_assoc]
      exact frameOffset _ _ 1048 1184 16 (by decide) (by decide) away
    have linkMem : finish.mem = written.mem := finalCall.memory
    have writeMem : written.mem.cells p = length.mem.cells p := by
      unfold written
      exact enc.outside p lenAway
    have optMem : length.mem.cells p = padded.mem.cells p := by
      unfold length finalLengthEntry
      exact kept
    have padMem : padded.mem.cells p = call.view.mem.cells p := sep i fits
    dsimp only [p] at linkMem writeMem optMem padMem
    rw [linkMem, writeMem, optMem, padMem]
  have hash : finish.reg 10#5 = call.floor + 864#64 :=
    finalCall.context.trans ((enc.regs _ (Or.inl rfl)).trans (shape.context.trans paddedCtx))
  have source : finish.reg 11#5 = call.floor + 936#64 :=
    finalCall.buffer.trans ((enc.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (shape.buffer.trans paddedBuffer))
  have stack : finish.reg 2#5 = call.floor + 752#64 := finalCall.stack.trans
    ((enc.regs _ (Or.inr (Or.inr (Or.inr rfl)))).trans (shape.stack.trans (front.stack.trans view.sp)))
  have final : CompressorInput finish [last] := by
    refine paddedCompression call finish last stack hash source pc finalCall.count
      (linkEven call finish 616 (by decide) (by decide) link) mem ?_
    intro j
    have initial := lastPadBlock_words s call.message.bytes.data count view.data.length size view.data.tail
      (padBlock_preservesCount s count view.data.length) extraReady stagedCount j
    simpa only [tail] using initial
  have lastBase : localBase finish = call.floor := by
    rw [localBase, reservedStack, stack]
    exact BitVec.add_sub_cancel _ _
  have lastHash : finish.reg 8#5 = call.floor + 864#64 := finalCall.preservedContext.trans finalCall.context.symm |>.trans hash
  have lastDest : finish.reg 9#5 = call.view.reg 11#5 :=
    finalCall.preservedOutput.trans ((enc.regs _ (Or.inr (Or.inl rfl))).trans
      (shape.output.trans (front.output.trans view.output)))
  exact ⟨opt, final, extraFrame, lastBase, lastHash, lastDest, stored⟩

end Crypto.SHA512OneShot.RISCV64
