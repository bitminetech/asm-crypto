import Proofs.SHA512OneShot.RISCV64FinalCompressionAdmission
import Proofs.SHA512OneShot.RISCV64WrapperResult

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute savedBase)
open Crypto.SHA512Block.RISCV64 (seedWrapperInitEntry seedWrapperEntered seedWrapperContext seedWrapperInit_effect
  enter_stack outsideFrame localBase wordOffset DigestDisjoint digestReset_effect hashSlot)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset address_delta)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)

private theorem frameOutsideOutput {base : Addr} (call : Invocation base) (p : Addr)
    (inside : (callMemory base call.cpu call.extent).frame.Contains p) :
    64 ≤ (p - call.view.reg 11#5).toNat := by
  apply caller_outside_delta _ call.caller.memory.digestValid
  intro overlap
  exact call.caller.memory.digestFrame p ⟨overlap, inside⟩

private theorem variableOffset (base : Addr) (a b : Nat) (fit : a+b < 2^64) :
    (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b - base).toNat = a + b := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem behindBuffer (base : Addr) (p : Nat) (small : p < 864) (c : Nat)
    (min : 864 ≤ c) (max : c ≤ 936) :
    128 ≤ (base + BitVec.ofNat 64 p - (base + BitVec.ofNat 64 c)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c < 2^64), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2^64),
    Nat.mod_eq_of_lt (by omega : 2^64 - c + p < 2^64)]
  omega

set_option maxRecDepth 8192 in
theorem finalABIFromCaller {base : Addr} (call : Invocation base) (g : FinalEntryGeometry call)
    (ready : FinalCompressorsReady call) :
    FinalABIInput call.finalState (call.message.bytes.size % 128) := by
  refine ⟨?_, ?_⟩
  · rw [g.link, BitVec.toNat_add]
    have align := call.caller.imageAligned
    change (base.toNat + 54) % 2^64 % 2 = 0
    omega
  · intro i j
    let off := 752 + 8 * i.val + j.val
    have high : off < 864 := by have := i.isLt; have := j.isLt; omega
    have low : 752 ≤ off := by dsimp [off]; omega
    have address : savedBase call.finalState + wordOffset i.val + BitVec.ofNat 64 j.val =
        call.floor + BitVec.ofNat 64 off := by
      rw [g.saved, wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp [off, Nat.add_assoc]
    have mark : (callMemory base call.cpu call.extent).frame.Contains (call.floor + BitVec.ofNat 64 off) :=
      caller_region_contains_offset _ call.caller.memory.frameValid _ (by change off < 1184; omega)
    have first := ready.firstBase
    have last := ready.lastBase
    have buffer := g.buffer
    have context := g.context
    have destination := g.output
    unfold Invocation.finalEntered at first last buffer context destination
    dsimp only
    rw [address, outsideFrame, outsideFrame, first, last, buffer, context, destination,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
    exact ⟨fun _ => low, low, behindBuffer _ _ high 936 (by decide) (by decide),
      (by decide : 64 ≤ 128).trans (behindBuffer _ _ high 864 (by decide) (by decide)),
      frameOutsideOutput call _ mark⟩

set_option maxRecDepth 8192 in
theorem finalizeFromCaller {base : Addr} (call : Invocation base) (g : FinalEntryGeometry call)
    (ready : FinalCompressorsReady call) :
    FinalBodyInput call.finalEntered (BitVec.ofNat 64 call.message.bytes.size)
      (firstPadBlock call.message.bytes.data) (lastPadBlock call.message.bytes.data) := by
  let n := call.message.bytes.size % 128
  let initial := call.finalEntered
  let prepared := finalLengthEntry initial n
  let compressed := digestCall prepared
  let returned := digestReturn prepared
  let count := BitVec.ofNat 64 call.message.bytes.size
  have natural : count.toNat = call.message.bytes.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.caller.memory.countFits)
  have tail : count.toNat % 128 = n := congrArg (· % 128) natural
  have compressor := runCompressor_one compressed _ ready.last
  have after := digestReset_effect returned
  have hash : (digestStart prepared).reg 8#5 = call.floor + 864#64 :=
    after.context.trans ((compressor.saved 1).trans ready.lastHash)
  have output : (digestStart prepared).reg 9#5 = call.view.reg 11#5 :=
    after.destination.trans ((compressor.saved 2).trans ready.lastDest)
  have digest : DigestDisjoint (digestStart prepared) := by
    intro i j
    rw [hashSlot, hash, output, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← show BitVec.ofNat 64 864 = 864#64 from rfl, ← BitVec.ofNat_add]
    apply frameOutsideOutput call
    exact caller_region_contains_offset _ call.caller.memory.frameValid _
      (by change 864 + (8 * i.val + j.val) < 1184; have := i.isLt; have := j.isLt; omega)
  refine ⟨g.data.length, padBlock_preservesCount _ _ g.data.length, ?_, ?_, ?_, ?_⟩
  · rw [tail]
    exact ready.first
  · rw [tail]
    exact ready.stored
  · rw [tail]
    exact ready.last
  · rw [tail]
    exact digest

set_option maxRecDepth 8192 in
theorem wrapperBodyOutsideFromCaller {base : Addr} (call : Invocation base) (g : FinalEntryGeometry call)
    (ready : FinalCompressorsReady call) (p : Addr) (high : 1064 ≤ (p - call.floor).toNat)
    (output : 64 ≤ (p - call.view.reg 11#5).toNat) :
    WrapperBodyOutside call.view call.message p := by
  have initContext : (seedWrapperInitEntry call.view).reg 10#5 = call.floor + BitVec.ofNat 64 864 := by
    have passed := seedWrapperInit_effect (seedWrapperEntered call.view)
    have here := passed.1.ctx.trans (enter_stack call.view 208)
    rw [show (seedWrapperInitEntry call.view).reg 10#5 = _ from here]
    change call.view.reg 2#5 - 320#64 = call.view.reg 2#5 - 1184#64 + 864#64
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨?_, updateOutsideFromCaller call p high, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [initContext]
    exact frameOffset _ _ 864 1064 72 (by decide) (by decide) high
  · rw [show savedBase (wrapperFinalEntry call.view call.message) = _ from g.saved]
    exact frameOffset _ _ 752 1064 104 (by decide) (by decide) high
  · intro _
    have first := ready.firstBase
    unfold Invocation.finalEntered Invocation.finalState at first
    rw [outsideFrame, first]
    exact (by decide : 752 ≤ 1064).trans high
  · have last := ready.lastBase
    unfold Invocation.finalEntered Invocation.finalState at last
    rw [outsideFrame, last]
    exact (by decide : 752 ≤ 1064).trans high
  · have buffer := g.buffer
    unfold Invocation.finalEntered Invocation.finalState at buffer
    rw [buffer]
    exact frameOffset _ _ 936 1064 128 (by decide) (by decide) high
  · have context := g.context
    unfold Invocation.finalEntered Invocation.finalState at context
    rw [context]
    exact frameOffset _ _ 864 1064 64 (by decide) (by decide) high
  · have destination := g.output
    unfold Invocation.finalEntered Invocation.finalState at destination
    rw [destination]
    exact output

set_option maxRecDepth 8192 in
theorem wrapperFromCaller {base : Addr} (call : Invocation base) : WrapperInput call.view call.message := by
  have geometry := finalEntryGeometry call
  have compressors := finalCompressorsFromCaller call
  refine ⟨callerInit call, updateFromCaller call, finalizeFromCaller call geometry compressors,
    finalABIFromCaller call geometry compressors, ?_, call.caller.returnAligned⟩
  intro i j
  let p := savedBase call.view + wordOffset i.val + BitVec.ofNat 64 j.val
  have baseAddr : savedBase call.view = call.floor + BitVec.ofNat 64 1072 := by
    change call.view.reg 2#5 - 112#64 = call.view.reg 2#5 - 1184#64 + 1072#64
    rw [show 1184#64 = 112#64 + 1072#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have position : p = call.floor + BitVec.ofNat 64 (1072 + (8 * i.val + j.val)) := by
    unfold p
    rw [baseAddr, wordOffset, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have fit : 1072 + (8 * i.val + j.val) < 1184 := by have := i.isLt; have := j.isLt; omega
  have inside : (callMemory base call.cpu call.extent).frame.Contains p := by
    rw [position]
    exact caller_region_contains_offset _ call.caller.memory.frameValid _ fit
  apply wrapperBodyOutsideFromCaller call geometry compressors p
  · rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1072 + (8 * i.val + j.val) < 2^64)]
    omega
  · exact frameOutsideOutput call p inside

theorem caller_reference {base : Addr} (call : Invocation base) :
    WrapperResult call.view (runSHA512 call.view call.message) call.message :=
  wrapper_reference call.view call.message (wrapperFromCaller call)

end Crypto.SHA512OneShot.RISCV64
