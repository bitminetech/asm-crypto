import Proofs.SHA512Blocks.RISCV64OrdinaryWrapperEnd
import Proofs.SHA512Blocks.RISCV64OrdinaryTailReference

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_mem frameSlot_index)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private abbrev rootSave (s : CPU) := savedBase s

private structure RootSlotGaps (sp p : Addr) : Prop where
  compressor : 752 ≤ (p - (sp - 1184#64)).toNat
  count : 8 ≤ (p - (sp - 432#64 + 104#64)).toNat
  hash : 64 ≤ (p - (sp - 320#64)).toNat
  size : 8 ≤ (p - (sp - 320#64 + 64#64)).toNat
  payload : 128 ≤ (p - (sp - 320#64 + 72#64)).toNat
  subcallSave : 104 ≤ (p - (sp - 432#64)).toNat
  init : 72 ≤ (p - (sp - 320#64)).toNat

private theorem rootSlotGaps (sp : Addr) (i : Fin 13) (j : Fin 8) :
    RootSlotGaps sp (sp - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  have cancel (p a b : Addr) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  constructor <;> simp only [wordOffset, BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel] <;>
    revert i j <;> decide +kernel

private theorem keepSaveCells (s : CPU) (locals : Nat) (p : Addr)
    (away : 104 ≤ (p - savedBase s).toNat) :
    (execute (callerEnter locals) s).mem.cells p = s.mem.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) (caller_enter_execution s locals).2.2).trans
    (writeWords_outside _ _ _ 13 p away)

private theorem updateBase {base : Addr} (c : Invocation base) :
    savedBase (updateEntry c.view) = c.view.reg 2#5 - 432#64 := by
  rw [savedBase, (ordinaryUpdateCursor c).2.2.1, BitVec.sub_sub]
  rfl

private theorem initArgsMemory (s : CPU) : (execute seedWrapperInit s).mem = s.mem := rfl
private theorem updateArgsMemory (s : CPU) : (execute seedWrapperUpdate s).mem = s.mem := rfl
private theorem finalArgsMemory (s : CPU) : (execute wrapperFinalArgs s).mem = s.mem := rfl

private theorem keepThroughInit (afterSave afterUpdate afterInit beforeInit beforeArgs : Arm64.Memory)
    (p : Addr) (save : afterSave.cells p = afterUpdate.cells p) (update : afterUpdate = afterInit)
    (seed : afterInit.cells p = beforeInit.cells p) (setup : beforeInit = beforeArgs) :
    afterSave.cells p = beforeArgs.cells p :=
  save.trans ((congrArg (fun m : Arm64.Memory => m.cells p) update).trans
    (seed.trans (congrArg (fun m : Arm64.Memory => m.cells p) setup)))

private theorem updateFrameKeeps {base : Addr} (c : Invocation base) (p : Addr)
    (outside : 104 ≤ (p - (c.view.reg 2#5 - 432#64)).toNat) :
    c.updateSaved.mem.cells p = (updateEntry c.view).mem.cells p :=
  keepSaveCells (updateEntry c.view) 0 p
    (Eq.mpr (congrArg (fun q : Addr => 104 ≤ (p - q).toNat) (updateBase c)) outside)

private theorem initFrameKeeps {base : Addr} (c : Invocation base) (p : Addr)
    (outside : 72 ≤ (p - (c.view.reg 2#5 - 320#64)).toNat) :
    (initialized c.view).mem.cells p = (initEntry c.view).mem.cells p :=
  (seedInitCall_result (initEntry c.view) (wrapperInitSail_fromCaller c).data).outside p
    (Eq.mpr (congrArg (fun q : Addr => 72 ≤ (p - q).toNat) (initContext c)) outside)

private theorem wrapperInitArgsMem (s : CPU) : (initEntry s).mem = (wrapperEntered s).mem :=
  initArgsMemory (wrapperEntered s)

private theorem wrapperUpdateArgsMem (s : CPU) : (updateEntry s).mem = (initialized s).mem :=
  updateArgsMemory (initialized s)

private theorem beforeBlocksKeepsRoot {base : Addr} (c : Invocation base) (p : Addr)
    (safe : RootSlotGaps (c.view.reg 2#5) p) :
    c.updateSaved.mem.cells p = (wrapperEntered c.view).mem.cells p :=
  keepThroughInit c.updateSaved.mem (updateEntry c.view).mem (initialized c.view).mem
    (initEntry c.view).mem (wrapperEntered c.view).mem p
    (updateFrameKeeps c p safe.subcallSave) (wrapperUpdateArgsMem c.view)
    (initFrameKeeps c p safe.init) (wrapperInitArgsMem c.view)

private theorem rootSlotInFrame {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    c.memory.frame.Contains (rootSave c.view + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  have addr : rootSave c.view = c.memory.frame.base + BitVec.ofNat 64 1072 := by
    change c.view.reg 2#5 - 112#64 = c.view.reg 2#5 - 1184#64 + 1072#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [addr, wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  refine caller_region_contains_offset _ c.caller.memory.frameValid _ ?_
  change 1072 + (8 * i.val + j.val) < 1184
  have := i.isLt
  have := j.isLt
  omega

private theorem appendTailWord {base : Addr} {before : CPU} {n : Nat}
    (setup : TailCopyMemory base (tailStart before) n) (p input : Addr)
    (gap : ∀ j : Fin 8, n ≤ (p + BitVec.ofNat 64 j.val - (tailStart before).reg 7#5).toNat)
    (initial : before.mem.read64 p = input) :
    (tailReturned before n).mem.read64 p = input :=
  (congrArg (fun m : Arm64.Memory => m.read64 p) (caller_return_memory 0 (tailStatus before n))).trans
    (tailStatusKeepsWord setup p input gap initial)

private theorem rootCellAfterBlocks {base : Addr} (c : Invocation base) (q : Addr)
    (safe : RootSlotGaps (c.view.reg 2#5) q) :
    (afterBlocks (updateEntry c.view)).mem.cells q = (wrapperEntered c.view).mem.cells q :=
  (afterBlockKeepsSaved c q safe.count safe.size safe.compressor safe.hash).trans
    (beforeBlocksKeepsRoot c q safe)

private theorem afterBlocksRootCell {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    (afterBlocks (updateEntry c.view)).mem.cells (rootSave c.view + wordOffset i.val + BitVec.ofNat 64 j.val) =
      (wrapperEntered c.view).mem.cells (rootSave c.view + wordOffset i.val + BitVec.ofNat 64 j.val) :=
  rootCellAfterBlocks c (rootSave c.view + wordOffset i.val + BitVec.ofNat 64 j.val) (rootSlotGaps (c.view.reg 2#5) i j)

private theorem keptWrapperSavedWord (s : CPU) (after : Arm64.Memory) (i : Fin 13)
    (cells : ∀ j : Fin 8,
      after.cells (rootSave s + wordOffset i.val + BitVec.ofNat 64 j.val) =
        (wrapperEntered s).mem.cells (rootSave s + wordOffset i.val + BitVec.ofNat 64 j.val)) :
    after.read64 (rootSave s + wordOffset i.val) = s.reg (frameSlot i.val).register :=
  (read64_eq_of_cells (rootSave s + wordOffset i.val) cells).trans (caller_enter_saved s 208 i)

private theorem afterBlocksRootWord {base : Addr} (c : Invocation base) (i : Fin 13) :
    (afterBlocks (updateEntry c.view)).mem.read64 (rootSave c.view + wordOffset i.val) =
      c.view.reg (frameSlot i.val).register :=
  keptWrapperSavedWord c.view (afterBlocks (updateEntry c.view)).mem i (afterBlocksRootCell c i)

private theorem upKeepsRootWord {base : Addr} (c : Invocation base) (i : Fin 13) :
    let p := rootSave c.view + wordOffset i.val
    (tailReturned (afterBlocks (updateEntry c.view)) (tailLength c)).mem.read64 p =
      c.view.reg (frameSlot i.val).register := by
  let before := afterBlocks (updateEntry c.view)
  let n := tailLength c
  let p := rootSave c.view + wordOffset i.val
  let word := c.view.reg (frameSlot i.val).register
  have args := ordinaryTailSetup c
  have dest : (tailStart before).reg 7#5 = c.view.reg 2#5 - 320#64 + 72#64 :=
    (Crypto.SHA512OneShot.RISCV64.tailCopySetup_effect before).destination.trans
      (congrArg (· + 72#64) (ordinaryTailEntry c).context)
  have apart (j : Fin 8) : n ≤ (p + BitVec.ofNat 64 j.val - (tailStart before).reg 7#5).toNat :=
    Eq.mpr (congrArg (fun q : Addr => n ≤ (p + BitVec.ofNat 64 j.val - q).toNat) dest)
      (args.memory.fit.trans (rootSlotGaps (c.view.reg 2#5) i j).payload)
  exact appendTailWord args.memory p word apart (afterBlocksRootWord c i)

private abbrev rootSlotWord {base : Addr} (c : Invocation base) (i : Fin 13) :=
  rootSave c.view + wordOffset i.val

private theorem markKeepsRoot {base : Addr} (c : Invocation base) (i : Fin 13) :
    (markEntry c).mem.read64 (rootSlotWord c i) =
      (arbitraryFinalEntry c.view c.message.bytes.size).mem.read64 (rootSlotWord c i) := by
  apply read64_eq_of_cells
  intro j
  let q := rootSlotWord c i + BitVec.ofNat 64 j.val
  have away := Eq.mpr (congrArg (fun a : Addr => 104 ≤ (q - a).toNat) (ordinaryFinalSaveBase c))
    (rootSlotGaps (c.view.reg 2#5) i j).subcallSave
  exact keepSaveCells (arbitraryFinalEntry c.view c.message.bytes.size) 0 q away

private theorem rootFinalGaps {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) (rootSlotWord c i + BitVec.ofNat 64 j.val) := by
  let q := rootSlotWord c i + BitVec.ofNat 64 j.val
  have safe := rootSlotGaps (c.view.reg 2#5) i j
  have gap : 64 ≤ (q - c.view.reg 11#5).toNat :=
    caller_outside_delta c.memory.digest c.caller.memory.digestValid q
      (fun hit => c.caller.memory.digestFrame q ⟨hit, rootSlotInFrame c i j⟩)
  exact ⟨safe.compressor, safe.count, safe.hash, safe.payload, gap⟩

attribute [local irreducible] emitFinal

private theorem preserveRootFinalCells {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    (emitFinal (lastReturned (lengthEntry c))).mem.cells (rootSlotWord c i + BitVec.ofNat 64 j.val) =
      (markEntry c).mem.cells (rootSlotWord c i + BitVec.ofNat 64 j.val) :=
  ordinaryFinalBodyKeepsCell c (rootSlotWord c i + BitVec.ofNat 64 j.val) (rootFinalGaps c i j)

private theorem localFinalReturnMemory (body : CPU) :
    (execute (callerLeave 0) (execute seedFinalizeStatus body)).mem = body.mem :=
  (caller_return_memory 0 (execute seedFinalizeStatus body)).trans (seedFinalizeStatus_effect body).2.2.1

private theorem joinRootWord (p w : Addr) (out body save args buffer : Arm64.Memory)
    (finish : out = body) (written : body.read64 p = save.read64 p) (marked : save.read64 p = args.read64 p)
    (final : args = buffer) (original : buffer.read64 p = w) : out.read64 p = w :=
  (congrArg (fun m : Arm64.Memory => m.read64 p) finish).trans
    (written.trans (marked.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) final).trans original)))

theorem ordinaryRootSavedSlot {base : Addr} (c : Invocation base) (i : Fin 13) :
    (ordinaryFinalOut c).mem.read64 (rootSlotWord c i) = c.view.reg (frameSlot i.val).register :=
  joinRootWord (rootSlotWord c i) (c.view.reg (frameSlot i.val).register)
    (ordinaryFinalOut c).mem (emitFinal (lastReturned (lengthEntry c))).mem (markEntry c).mem
    (arbitraryFinalEntry c.view c.message.bytes.size).mem (arbitraryUpdated c.view c.message.bytes.size).mem
    (localFinalReturnMemory (emitFinal (lastReturned (lengthEntry c))))
    (read64_eq_of_cells (rootSlotWord c i) (preserveRootFinalCells c i)) (markKeepsRoot c i)
    (finalArgsMemory (arbitraryUpdated c.view c.message.bytes.size)) (upKeepsRootWord c i)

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

private theorem ordinaryFinalOutStack {base : Addr} (c : Invocation base) :
    (ordinaryFinalOut c).reg 2#5 = reservedStack c.view 208 :=
  (ordinaryFinalABI c).stack.trans ((ordinaryFinalEntry c).stack.trans rfl)

theorem ordinaryWrapperABI {base : Addr} (c : Invocation base) :
    CallABIResult c.view (arbitraryDone c.view c.message.bytes.size) :=
  restoreWrapper c.view (ordinaryFinalOut c) (ordinaryFinalOutStack c)
    (ordinaryRootSavedSlot c) c.caller.returnAligned

theorem ordinaryWrapper_digestMemory {base : Addr} (c : Invocation base) :
    (arbitraryDone c.view c.message.bytes.size).mem = (emitFinal (lastReturned (lengthEntry c))).mem := by
  have root := (caller_return_memory 208 (arbitraryClosing c.view c.message.bytes.size)).trans
    (seedFinalizeStatus_effect (ordinaryFinalOut c)).2.2.1
  have localReturn := (caller_return_memory 0 (ordinaryFinalStatus c)).trans
    (seedFinalizeStatus_effect (emitFinal (lastReturned (lengthEntry c)))).2.2.1
  exact root.trans localReturn

end Crypto.SHA512Blocks.RISCV64.Caller
