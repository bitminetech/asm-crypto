import Proofs.SHA512OneShot.RISCV64WrapperFrame
import Proofs.SHA512Block.RISCV64SeedWrapperResult

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute callerLeave caller_return_memory caller_return_pc caller_return_stack
  caller_return_slot frameSlotAddress savedOffset savedBase reservedStack align_link caller_enter_execution)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.SHA512Block.RISCV64 (SeedInitInput seedWrapperInitEntry seedWrapperUpdateEntry seedUpdateEntered
  seedFinalizeEntered seedFinalizeEntered_register seedFinalizeStatus seedFinalizeStatus_effect seedWrapperEntered
  callerLeave_keeps_status seedWrapperFinal_effect seedWrapperContext wrapperUpdateEntry_view wordOffset)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Reference.SHA512Block (initial compress)
open Crypto.Reference.SHA512Digest (messageBlocks firstPadBlock lastPadBlock hash_after_padding sha512)

def completeWrapper (out : CPU) := execute (callerLeave 208) (execute seedFinalizeStatus out)

def runSHA512 (s : CPU) (message : ByteList) := completeWrapper (wrapperFinalOut s message)

structure WrapperInput (s : CPU) (message : ByteList) : Prop where
  init : SeedInitInput (seedWrapperInitEntry s)
  update : UpdateReferenceInput (seedWrapperUpdateEntry s) message
  final : FinalBodyInput (seedFinalizeEntered (wrapperFinalEntry s message))
    (BitVec.ofNat 64 message.bytes.size) (firstPadBlock message.bytes.data) (lastPadBlock message.bytes.data)
  finalizeABI : FinalABIInput (wrapperFinalEntry s message) (message.bytes.size % 128)
  saved : ∀ i : Fin 13, ∀ j : Fin 8,
    WrapperBodyOutside s message (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val)
  returnEven : (s.reg 1#5).toNat % 2 = 0

structure WrapperResult (s out : CPU) (message : ByteList) : Prop where
  abi : CallABIResult s out
  digest : ∀ i : Fin 64, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
    (sha512 message).2[i.val].toBitVec

private theorem restoreWrapper (s inner : CPU) (stack : inner.reg 2#5 = reservedStack s 208)
    (saved : ∀ i : Fin 13, inner.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register)
    (even : (s.reg 1#5).toNat % 2 = 0) :
    CallABIResult s (execute (callerLeave 208) (execute seedFinalizeStatus inner)) := by
  let state := execute seedFinalizeStatus inner
  have status := seedFinalizeStatus_effect inner
  have sp : state.reg 2#5 = reservedStack s 208 := status.2.1.trans stack
  have words (i : Fin 13) : state.mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register :=
    (congrArg (fun m => m.read64 (savedBase s + wordOffset i.val)) status.2.2.1).trans (saved i)
  have restoreBase : reservedStack s 208 + 208#64 = savedBase s := by
    unfold reservedStack savedBase
    change s.reg 2#5 - (208#64 + 112#64) + 208#64 = s.reg 2#5 - 112#64
    rw [BitVec.add_comm 208#64, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  change CallABIResult s (execute (callerLeave 208) state)
  refine ⟨?_, ?_, (callerLeave_keeps_status state 208).trans status.1, ?_⟩
  · rw [caller_return_stack, sp, reservedStack, BitVec.sub_add_cancel]
  · rw [caller_return_pc, sp, show BitVec.ofNat 64 208 = 208#64 from rfl, restoreBase]
    have link : state.mem.read64 (savedBase s) = s.reg 1#5 := by simpa [wordOffset] using words 0
    rw [link]
    exact align_link _ even
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [caller_return_slot 208 state _ present, frameSlotAddress, sp, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 208 = 208#64 from rfl, restoreBase]
    exact words i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem wrapper_reference (s : CPU) (message : ByteList) (ready : WrapperInput s message) :
    WrapperResult s (runSHA512 s message) message := by
  let updateEntry := seedWrapperUpdateEntry s
  let updated := wrapperUpdateOut s message
  let finalEntry := wrapperFinalEntry s message
  let finalOpen := seedFinalizeEntered finalEntry
  let finalOut := wrapperFinalOut s message
  let n := message.bytes.size % 128
  let count := BitVec.ofNat 64 message.bytes.size
  have natural : count.toNat = message.bytes.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ready.update.lengthFit)
  have tail : count.toNat % 128 = n := congrArg (· % 128) natural
  have update := messageUpdate_reference updateEntry message ready.update
  have data := wrapperFinal_data s message ready.init update
  have formal : FinalABIInput finalEntry (count.toNat % 128) := by
    rw [tail]
    exact ready.finalizeABI
  have final := runFinalize_abi finalEntry count (firstPadBlock message.bytes.data) (lastPadBlock message.bytes.data)
    ready.final formal
  rw [tail] at final
  have after := seedWrapperFinal_effect updated
  have earlier := wrapperUpdateEntry_view s ready.init
  have entryStack : updateEntry.reg 2#5 = seedWrapperContext s := by
    have actual := Crypto.SHA512Block.RISCV64.enter_stack updateEntry 0
    have equality : updateEntry.reg 2#5 - 112#64 = seedWrapperContext s - 112#64 :=
      actual.symm.trans earlier.sp
    simpa only [BitVec.sub_add_cancel] using congrArg (· + 112#64) equality
  have stack : finalOut.reg 2#5 = reservedStack s 208 :=
    final.1.stack.trans (after.1.sp.trans (update.abi.stack.trans entryStack))
  have saved := wrapperBody_saved s message ready.init ready.update ready.final ready.saved
  have result : CallABIResult s (runSHA512 s message) := restoreWrapper s finalOut stack saved ready.returnEven
  have mem : (runSHA512 s message).mem = finalOut.mem :=
    (caller_return_memory 208 (execute seedFinalizeStatus finalOut)).trans (seedFinalizeStatus_effect finalOut).2.2.1
  have dst : finalEntry.reg 11#5 = s.reg 11#5 :=
    (seedFinalizeEntered_register finalEntry 11#5 (by decide)).symm.trans data.dst
  have ctx : finalEntry.reg 10#5 = finalOpen.reg 10#5 := (seedFinalizeEntered_register finalEntry 10#5 (by decide)).symm
  refine ⟨result, ?_⟩
  intro i
  rw [mem, ← dst]
  have bytes := final.2 i
  rw [ctx, data.hash] at bytes
  have spec := hash_after_padding message.bytes.data
    ((messageBlocks message.bytes.data).foldl (fun h block => compress block h) initial) rfl
  change finalOut.mem.read8 (finalEntry.reg 11#5 + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.SHA512Digest.hash message.bytes.data)[i.val].toBitVec
  rw [spec]
  exact bytes

private theorem wrapper_return_cells (s : CPU) (p : Addr) :
    (completeWrapper s).mem.cells p = s.mem.cells p :=
  congrArg (fun m => m.cells p)
    ((caller_return_memory 208 (execute seedFinalizeStatus s)).trans (seedFinalizeStatus_effect s).2.2.1)

structure WrapperFrameAt (entry out : CPU) (p : Addr) : Prop where
  cell : out.mem.cells p = entry.mem.cells p

private theorem combineWrapperFrame (entry started final : CPU) (p : Addr)
    (body : final.mem.cells p = started.mem.cells p)
    (save : started.mem.cells p = entry.mem.cells p) :
    WrapperFrameAt entry (completeWrapper final) p :=
  ⟨(wrapper_return_cells final p).trans (body.trans save)⟩

private theorem wrapper_save_cells (s : CPU) (p : Addr) (outside : 104 ≤ (p - savedBase s).toNat) :
    (seedWrapperEntered s).mem.cells p = s.mem.cells p := by
  rw [seedWrapperEntered, (caller_enter_execution s 208).2.2]
  exact writeWords_outside _ _ _ 13 p outside

set_option maxRecDepth 8192 in
theorem wrapper_outside (s : CPU) (message : ByteList) (ready : WrapperInput s message)
    (p : Addr) (body : WrapperBodyOutside s message p) (saved : 104 ≤ (p - savedBase s).toNat) :
    WrapperFrameAt s (runSHA512 s message) p :=
  combineWrapperFrame s (seedWrapperEntered s) (wrapperFinalOut s message) p
    (wrapperBody_outside s message ready.init ready.update ready.final p body)
    (wrapper_save_cells s p saved)

end Crypto.SHA512OneShot.RISCV64
