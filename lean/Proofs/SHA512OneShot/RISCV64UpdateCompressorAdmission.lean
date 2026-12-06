import Proofs.SHA512OneShot.RISCV64UpdateAdmission
import Proofs.SHA512OneShot.RISCV64UpdateBlocks

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.Poly1305.RISCV64 (reservedStack execute savedBase caller_enter_execution)
open Crypto.SHA512Block.RISCV64 (seedUpdateEntered seedWrapperInitEntry seedWrapperUpdateEntry seedWrapperContext
  wrapperUpdateEntry_view seedWrapperUpdate_pc seedUpdateBeforeBlocks seedUpdateInput contextCount outsideFrame localBase wordOffset messageWord
  seedUpdateCheckBlocks)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell write64_cells_outside address_delta)

private theorem contextOffset (p : Addr) (offset : Nat) (fit : offset < 64) :
    752 ≤ (p - 320#64 + BitVec.ofNat 64 offset - (p - 1184#64)).toNat := by
  have base : p - 320#64 = p - 1184#64 + BitVec.ofNat 64 864 := by
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [base, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem nativeGeometry (s : CPU) (blocks : List Block) (floor ctx : Addr)
    (fit : blocks.length < 2^64) (nonempty : blocks ≠ [])
    (allCount : s.reg 12#5 = BitVec.ofNat 64 blocks.length)
    (stackBase : localBase s = floor) (hashAddr : s.reg 10#5 = ctx)
    (hashAway : ∀ j < 64, 752 ≤ (ctx + BitVec.ofNat 64 j - floor).toNat)
    (imgAway : ∀ j < 640, 1184 ≤ (s.pc + 0x600#64 + BitVec.ofNat 64 j - floor).toNat)
    (srcAway : ∀ i : Fin blocks.length, ∀ j < 128,
      1184 ≤ (sourceAt s i.val + BitVec.ofNat 64 j - floor).toNat)
    (ctxOffset : ctx = floor + BitVec.ofNat 64 864)
    (constants : ∀ i : Fin 80, s.mem.read64 (s.pc + 0x600#64 + wordOffset i.val) =
      Crypto.Reference.SHA512Block.roundConstant i)
    (words : ∀ i : Fin blocks.length, ∀ j : Fin 16, messageWord s.mem (sourceAt s i.val) j.val = (blocks.get i).get j)
    (even : (s.reg 1#5).toNat % 2 = 0) : CompressorInput s blocks := by
  refine ⟨fit, nonempty, allCount, ?_, ?_, ?_, constants, ?_, ?_, words, even⟩
  · intro j h
    rw [outsideFrame, stackBase, hashAddr]
    exact hashAway j h
  · intro j h
    rw [outsideFrame, stackBase]
    exact (by decide : 752 ≤ 1184).trans (imgAway j h)
  · intro j h
    rw [hashAddr, ctxOffset]
    exact frameOffset _ _ 864 1184 64 (by decide) (by decide) (imgAway j h)
  · intro i j h
    rw [outsideFrame, stackBase]
    exact (by decide : 752 ≤ 1184).trans (srcAway i j h)
  · intro i j h
    rw [hashAddr, ctxOffset]
    exact frameOffset _ _ 864 1184 64 (by decide) (by decide) (srcAway i j h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem updateCompressor_fromCaller {base : Addr} (call : Invocation base)
    (nonempty : messageBlocks call.message.bytes.data ≠ []) :
    CompressorInput (fullCall (seedUpdateBeforeBlocks (seedUpdateEntered (seedWrapperUpdateEntry call.view))))
      (messageBlocks call.message.bytes.data) := by
  let s := call.view
  let count := BitVec.ofNat 64 call.message.bytes.size
  let init := callerInit call
  let entry := seedUpdateEntered (seedWrapperUpdateEntry s)
  let data := seedUpdateBeforeBlocks entry
  let gate := execute seedUpdateCheckBlocks data
  let run := fullCall data
  let blocks := messageBlocks call.message.bytes.data
  let floor := s.reg 2#5 - 1184#64
  let ctx := seedWrapperContext s
  have well := call.caller.memory
  have loaded := wrapperUpdate_encoded call init
  have empty := (wrapperUpdate_initial s init).1
  have view := wrapperUpdateEntry_view s init
  have entryPC : entry.pc = base + 204#64 := by
    change (seedUpdateEntered (seedWrapperUpdateEntry s)).pc = _
    rw [seedUpdateEntered, (caller_enter_execution (seedWrapperUpdateEntry s) 0).2.1,
      seedWrapperUpdate_pc s init, show s.pc = base from call.caller.pc, BitVec.add_assoc]
    rfl
  have front := emptyUpdate_effect entry count empty loaded.count
  have select := fullBlockGate_effect data
  have launch := updateFullCall_effect gate
  have cnt : (data.reg 18#5 >>> 7) = BitVec.ofNat 64 blocks.length := by
    rw [show data.reg 18#5 = _ from front.bytes]
    exact call.blockCount
  have fit : blocks.length < 2^64 := by
    have size := well.countFits
    rw [show blocks.length = _ from messageBlocks_length call.message.bytes.data]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) size
  have value : data.reg 18#5 >>> 7 ≠ 0#64 := by
    rw [cnt]
    intro zero
    have n := congrArg BitVec.toNat zero
    change blocks.length % 2^64 = 0 at n
    rw [Nat.mod_eq_of_lt fit] at n
    exact nonempty (List.length_eq_zero_iff.mp n)
  have hash : run.reg 10#5 = ctx := launch.hash.trans (select.context.trans (front.context.trans view.ctx))
  have sp : run.reg 2#5 = ctx - 112#64 := launch.stack.trans (select.stack.trans (front.stack.trans view.sp))
  have frame : localBase run = floor := by
    rw [localBase, reservedStack, sp]
    change (s.reg 2#5 - 320#64) - 112#64 - 752#64 = s.reg 2#5 - 1184#64
    simp [BitVec.sub_sub]
  have ctxOff : ctx = floor + BitVec.ofNat 64 864 := by
    change s.reg 2#5 - 320#64 = s.reg 2#5 - 1184#64 + 864#64
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have callPC : gate.pc = base + 308#64 := by
    rw [show gate.pc = _ from select.cursor, if_neg value, show data.pc = _ from front.cursor,
      show entry.pc = _ from entryPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have table : run.pc + 0x600#64 = base + 2240#64 := by
    rw [show run.pc = _ from launch.cursor, callPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have tableIn (i : Nat) (bound : i < 640) :
      (callMemory base call.cpu call.extent).image.Contains (base + 2240#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2240 = 2240#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ well.imageValid _ (by change 2240 + i < 2944; omega)
  have input : run.reg 11#5 = s.reg 10#5 + BitVec.ofNat 64 call.message.offset := by
    rw [show run.reg 11#5 = _ from launch.input, show gate.reg 9#5 = _ from select.source,
      show data.reg 9#5 = _ from front.source, seedUpdateInput, loaded.offset, view.src]
    rfl
  have messageIn (i : Nat) (bound : i < call.message.bytes.size) :
      (callMemory base call.cpu call.extent).input.Contains (run.reg 11#5 + BitVec.ofNat 64 i) := by
    apply well.payload_inside
    rw [input]
    exact caller_region_contains_offset _ well.payload_valid i bound
  have store : run.mem = entry.mem.write64 (entry.reg 10#5 + 64#64) count :=
    launch.memory.trans (select.memory.trans front.memory)
  have countOffset : entry.reg 10#5 + 64#64 = floor + BitVec.ofNat 64 928 := by
    rw [show entry.reg 10#5 = ctx from view.ctx, ctxOff, BitVec.add_assoc]
    rfl
  have contents (p : Addr) (away : 1184 ≤ (p - floor).toNat) :
      run.mem.cells p = s.mem.cells p := by
    have apart : 8 ≤ (p - (entry.reg 10#5 + 64#64)).toNat := by
      rw [countOffset]
      exact frameOffset _ _ 928 1184 8 (by decide) (by decide) away
    rw [store, write64_cells_outside _ _ _ _ apart]
    exact wrapperUpdate_outside s init p away
  refine nativeGeometry run blocks floor ctx fit nonempty (launch.blocks.trans (select.count.trans cnt)) frame hash
    ?_ ?_ ?_ ctxOff ?_ ?_ ?_
  · intro j h
    exact contextOffset _ j h
  · intro i h
    rw [table]
    exact well.frame_outside (.inr (.inr (tableIn i h)))
  · intro i j bound
    have limit : i.val < call.message.bytes.size / 128 := by
      exact lt_of_lt_of_eq i.isLt (messageBlocks_length call.message.bytes.data)
    unfold sourceAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact well.frame_outside (.inl (messageIn _ (by omega)))
  · intro i
    rw [table]
    have reads : run.mem.read64 (base + 2240#64 + wordOffset i.val) =
        s.mem.read64 (base + 2240#64 + wordOffset i.val) := by
      apply read64_eq_of_cells
      intro j
      apply contents
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact well.frame_outside (.inr (.inr (tableIn _ (by have := i.isLt; have := j.isLt; omega))))
    rw [reads]
    exact (Crypto.Keccak256.logical_read64 _ _ _ _).trans (call.caller.code.constants i)
  · intro i j
    have bytes : MessageBytes run.mem (run.reg 11#5) call.message.bytes.data := by
      intro k bound
      have away := well.frame_outside (.inl (messageIn k bound))
      have unchanged := read8_of_cell _ (contents _ away)
      rw [unchanged, input]
      exact call.messageBytes k bound
    exact messageWords run.mem (run.reg 11#5) call.message.bytes.data bytes i j
  · rw [show run.reg 1#5 = _ from launch.link, callPC, BitVec.add_assoc, BitVec.toNat_add]
    have align := call.caller.imageAligned
    change (base.toNat + 322) % 2^64 % 2 = 0
    omega

end Crypto.SHA512OneShot.RISCV64
