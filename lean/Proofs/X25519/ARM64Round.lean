import Proofs.X25519.ARM64CallFrame
import Proofs.X25519.ARM64ScalarFrame
import Proofs.X25519.ARM64LoopControl
import Proofs.X25519.ARM64MaskReplay
import Proofs.X25519.ARM64NestedAccess

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (Region)
open Crypto.X25519Cswap (maskWord)
open Crypto.X25519.Mul.Standard.ARM64 (scratch StackRead StackWrite)

def swapCodeLoaded (base : BitVec 64) (s : Arm64.State) : Prop :=
  (Crypto.X25519Cswap.ARM64.image (base + BitVec.ofNat 64 (routineOffset .cswap))).CodeLoaded s.mem

private theorem swaps_combine (words : FieldImage) (swap : Bool) :
    exchangeSlots (exchangeSlots words .x2 .x3 swap) .z2 .z3 swap = words.swap swap := by
  funext slot
  cases swap <;> cases slot <;> simp (config := {decide := true}) [exchangeSlots, FieldImage.store, FieldImage.swap]

theorem WorkReady.same_memory {base : BitVec 64} {before after : Arm64.State}
    (ready : WorkReady base before) (mem : after.mem = before.mem) (sp : after.sp = before.sp)
    (live : after.status = .Running) : WorkReady base after := by
  refine ⟨mem.symm ▸ ready.top, fun job => mem.symm ▸ ready.bodies job, ⟨?_, ?_⟩, ?_, ?_, live⟩
  · intro slot i
    rw [mem, sp]
    exact ready.slots.reads slot i
  · intro slot i
    rw [mem, sp]
    exact ready.slots.writes slot i
  · unfold Arm64.State.spAligned
    rw [sp]
    exact ready.aligned
  · rw [scratch, mem, sp]
    exact ready.stack

structure SwapPairAt (base : BitVec 64) (firstSite secondSite : Fin 24) (swap : Bool) (start out : Arm64.State) : Prop where
  swaps : ∃ first, InvokedSwap base firstSite .x2 .x3 swap start first ∧
    InvokedSwap base secondSite .z2 .z3 swap first out
  points : fieldImage out.mem out.sp = (fieldImage start.mem start.sp).swap swap
  pc : out.pc = base + BitVec.ofNat 64 (siteAt secondSite) + 4
  sp : out.sp = start.sp
  kept : ∀ r : BitVec 5, Crypto.AES128CTR.ARM64.nativeSaved r.toNat = true → r ≠ 30#5 →
    out.readReg64 (.gpr r) = start.readReg64 (.gpr r)
  grants : WorkReady base out
  code : swapCodeLoaded base out

set_option maxRecDepth 8192 in
theorem invoke_swap_pair {base : BitVec 64} {s : Arm64.State} (firstSite secondSite : Fin 24) (swap : Bool)
    (planX : planAt firstSite = .swap .x2 .x3)
    (planZ : planAt secondSite = .swap .z2 .z3)
    (adjacent : BitVec.ofNat 64 (siteAt firstSite) + 4#64 =
      BitVec.ofNat 64 (prepareOffset secondSite))
    (entry : s.pc = base + BitVec.ofNat 64 (prepareOffset firstSite)) (ready : WorkReady base s)
    (full : (⟨s.sp, 512⟩ : Region).Valid) (linked : swapCodeLoaded base s)
    (mask : s.readReg64 .x19 = maskWord swap) :
    ∃ out, SwapPairAt base firstSite secondSite swap s out := by
  have apartX : Slot.x2 ≠ Slot.x3 := by decide
  have apartZ : Slot.z2 ≠ Slot.z3 := by decide
  obtain ⟨first, runX⟩ := invoke_swap firstSite swap planX apartX entry ready.running ready.top linked
    (swap_prepared_access firstSite planX ready.slots full apartX) mask
  have readyX := runX.ready ready full apartX mask
  have linkedX : swapCodeLoaded base first := runX.image_kept linked
  have firstStack : first.sp = s.sp := runX.effect.stack.trans (swapPrepared_stack firstSite s)
  have fullX : (⟨first.sp, 512⟩ : Region).Valid := by rw [firstStack]; exact full
  have next : first.pc = base + BitVec.ofNat 64 (prepareOffset secondSite) :=
    runX.returned.trans ((BitVec.add_assoc base _ _).trans (congrArg (base + ·) adjacent))
  have maskX : first.readReg64 .x19 = maskWord swap :=
    (runX.keeps_reg 19 (by decide) (by decide)).trans mask
  obtain ⟨out, runZ⟩ := invoke_swap secondSite swap planZ apartZ next readyX.running readyX.top linkedX
    (swap_prepared_access secondSite planZ readyX.slots fullX apartZ) maskX
  have readyZ := runZ.ready readyX fullX apartZ maskX
  have stackZ := runZ.effect.stack.trans (swapPrepared_stack secondSite first)
  refine ⟨out, ⟨first, runX, runZ⟩, ?_, runZ.returned, stackZ.trans firstStack, ?_, readyZ, runZ.image_kept linkedX⟩
  · rw [runZ.output, runX.output, swaps_combine]
  · intro r saved notLink
    exact (runZ.keeps_reg r saved notLink).trans (runX.keeps_reg r saved notLink)

abbrev SwapPairRun (base : BitVec 64) := SwapPairAt base 0 1

theorem invoke_round_swaps {base : BitVec 64} {s : Arm64.State} (swap : Bool)
    (entry : s.pc = base + 156#64) (ready : WorkReady base s)
    (full : (⟨s.sp, 512⟩ : Region).Valid) (linked : swapCodeLoaded base s)
    (mask : s.readReg64 .x19 = maskWord swap) :
    ∃ out, SwapPairRun base swap s out :=
  invoke_swap_pair 0 1 swap rfl rfl rfl entry ready full linked mask

open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

private def keepsRoundRegs (r : Nat) : Bool := decide (r = 20 ∨ r = 22)

private theorem latch_frame (s : Arm64.State) :
    RegisterFrame keepsRoundRegs s (runDecoded advance s) := by
  apply decoded_register_frame
  decide +kernel

private theorem remember_bytes : checkStraightLine image 188 [rememberBit] = true := by decide +kernel

structure RoundRun (base : BitVec 64) (start out : Arm64.State) (scalar : Nat) (i : Fin 255)
    (previous : Bool) : Prop where
  maskPath : ∃ first last,
    Replay (image base) start (setupIndex ++ [fetchLimb]) first (runDecoded (setupIndex ++ [fetchLimb]) start) ∧
    Replay (image base) (runDecoded (setupIndex ++ [fetchLimb]) start) (indexedShift :: maskTail)
      last (runDecoded swapMaskCode start)
  calls : ∃ beforeWork afterWork,
    SwapPairRun base (previous != scalar.testBit i.val) (runDecoded swapMaskCode start) beforeWork ∧
    (∃ trace, Replay (image base) beforeWork [rememberBit] trace (execute rememberBit beforeWork)) ∧
    WorkCalls base 0 18 (execute rememberBit beforeWork) afterWork ∧
    (∃ trace, Replay (image base) afterWork advance trace out)
  reads : ∀ p n, start.mem.canRead p n = true → out.mem.canRead p n = true
  writes : ∀ p n, out.mem.canWrite p n = start.mem.canWrite p n
  ladder : project (fieldImage out.mem out.sp).residues (scalar.testBit i.val) =
    ladderStep ((fieldImage start.mem start.sp).residues .u) (scalar.testBit i.val)
      (project (fieldImage start.mem start.sp).residues previous)
  coordinate : (fieldImage out.mem out.sp).residues .u = (fieldImage start.mem start.sp).residues .u
  pc : out.pc = base + (if 0 < i.val then 128#64 else 484#64)
  nextIndex : out.readReg64 .x21 = BitVec.ofNat 64 i.val - 1
  previousBit : out.readReg64 .x22 = BitVec.ofNat 64 (scalar.testBit i.val).toNat
  sp : out.sp = start.sp
  destination : out.readReg64 .x20 = start.readReg64 .x20
  code : ∀ p : Arm64.Program, p.CodeLoaded start.mem → p.CodeLoaded out.mem
  cellsOutside : ∀ p : BitVec 64,
    (∀ slot : Slot, 32 ≤ (p - (start.sp + BitVec.ofNat 64 slot.offset)).toNat) →
    64 ≤ (p - (start.sp - 64#64)).toNat → out.mem.cells p = start.mem.cells p
  scalarCells : ∀ j < 32, out.mem.cells (start.sp + BitVec.ofNat 64 j) =
    start.mem.cells (start.sp + BitVec.ofNat 64 j)
  ready : WorkReady base out
  swapCode : swapCodeLoaded base out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem run_round {base : BitVec 64} {s : Arm64.State} (scalar : Nat) (i : Fin 255) (previous : Bool)
    (pc : s.pc = base + 128#64) (ready : WorkReady base s) (linked : swapCodeLoaded base s)
    (stack : (⟨s.sp, 512⟩ : Region).Valid) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (old : s.readReg64 .x22 = BitVec.ofNat 64 previous.toNat)
    (readable : s.mem.canRead (limbAddress s i.val) 8 = true)
    (limb : s.mem.read64 (limbAddress s i.val) = scalarLimb scalar (i.val / 64)) :
    ∃ out, RoundRun base s out scalar i previous := by
  let masked := runDecoded swapMaskCode s
  let bit := scalar.testBit i.val
  obtain ⟨mask, picked, keptIndex, sp, memory, running, location⟩ :=
    swapMask_effect s scalar i previous counter old readable limb
  have markedPC : masked.pc = base + 156#64 := by
    rw [show masked.pc = s.pc + 28 from location, pc, BitVec.add_assoc]
    rfl
  have markedStack : (⟨masked.sp, 512⟩ : Region).Valid := by rw [show masked.sp = s.sp from sp]; exact stack
  have marks := ready.same_memory memory sp (running.trans ready.running)
  have maskWordValue : masked.readReg64 .x19 = maskWord (previous != bit) := by
    exact mask
  have swapMasked : swapCodeLoaded base masked := by
    unfold swapCodeLoaded
    rw [show masked.mem = s.mem from memory]
    exact linked
  obtain ⟨swapped, passed⟩ := invoke_round_swaps (previous != bit) markedPC marks markedStack swapMasked maskWordValue
  let remembered := execute rememberBit swapped
  have remember := rememberBit_effect swapped
  have customPC : remembered.pc = base + BitVec.ofNat 64 (fieldPC 0) := by
    change (execute rememberBit swapped).pc = _
    rw [remember, pc_advance]
    change swapped.pc + 4 = _
    rw [passed.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have memBit : remembered.mem = swapped.mem := by change (execute rememberBit swapped).mem = _; rw [remember]; rfl
  have spBit : remembered.sp = swapped.sp := by change (execute rememberBit swapped).sp = _; rw [remember]; rfl
  have liveBit : remembered.status = .Running := by change (execute rememberBit swapped).status = _; rw [remember]; exact passed.grants.running
  have workReady := passed.grants.same_memory memBit spBit liveBit
  have selected : fieldImage remembered.mem remembered.sp =
      (fieldImage s.mem s.sp).swap (previous != bit) := by
    rw [memBit, spBit, passed.points, memory, sp]
  obtain ⟨worked, calls, resources, returned, results, coordinate⟩ := work_round selected customPC workReady
  have countValue : worked.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    have same : worked.readReg64 .x21 = remembered.readReg64 .x21 :=
      calls.keeps_reg 21 (by decide) (by decide)
    rw [same]
    change (execute rememberBit swapped).readReg64 .x21 = _
    rw [remember, reg_advance]
    exact (passed.kept 21 (by decide) (by decide)).trans (keptIndex.trans counter)
  have previousValue : worked.readReg64 .x22 = BitVec.ofNat 64 bit.toNat := by
    have same : worked.readReg64 .x22 = remembered.readReg64 .x22 :=
      calls.keeps_reg 22 (by decide) (by decide)
    rw [same]
    change (execute rememberBit swapped).readReg64 .x22 = _
    rw [remember, reg_advance]
    exact (passed.kept 23 (by decide) (by decide)).trans picked
  obtain ⟨finalPC, finalCount, finalMem, finalStatus⟩ := round_latch worked i countValue
  have finalSP : (runDecoded advance worked).sp = worked.sp := by
    simp only [advance, runDecoded, Arm64.execInstWithSvc]
    split <;> rfl
  have carried : (runDecoded advance worked).readReg64 .x22 = BitVec.ofNat 64 bit.toNat :=
    ((latch_frame worked).regs 22 (by decide)).trans previousValue
  have spChain : worked.sp = s.sp := calls.keeps_sp.trans (spBit.trans (passed.sp.trans sp))
  have stageCode : swapCodeLoaded base remembered := by
    unfold swapCodeLoaded
    rw [memBit]
    exact passed.code
  have passedCode : swapCodeLoaded base worked := calls.image_kept stageCode
  have finalCode : swapCodeLoaded base (runDecoded advance worked) := by
    unfold swapCodeLoaded
    rw [finalMem]
    exact passedCode
  have marked := mask_replay pc ready.top ready.running scalar i previous counter old readable limb
  have atRemember : swapped.pc = base + BitVec.ofNat 64 188 := by
    exact passed.pc.trans (BitVec.add_assoc _ _ _)
  have rememberPath := fragment_replay remember_bytes atRemember passed.grants.top liveBit
  have atLatch : worked.pc = base + BitVec.ofNat 64 476 := returned
  have latchPath := fragment_replay loop_control_bytes.2.1 atLatch resources.top
    (finalStatus.trans resources.running)
  refine ⟨runDecoded advance worked, marked, ⟨swapped, worked, passed, rememberPath, calls, latchPath⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, carried,
    finalSP.trans spChain, ?_, ?_, ?_, ?_, resources.same_memory finalMem finalSP (finalStatus.trans resources.running),
    finalCode⟩
  · intro p n read
    obtain ⟨_, x, z⟩ := passed.swaps
    rw [finalMem]
    apply calls.keeps_read
    rw [memBit]
    apply z.keeps_read
    apply x.keeps_read
    rwa [show masked.mem = s.mem from memory]
  · intro p n
    obtain ⟨_, x, z⟩ := passed.swaps
    rw [finalMem, calls.keeps_write, memBit, z.keeps_write, x.keeps_write,
      show masked.mem = s.mem from memory]
  · rw [finalMem, finalSP]
    exact results
  · rw [finalMem, finalSP]
    exact coordinate
  · rw [finalPC, returned]
    by_cases more : 0 < i.val
    · rw [if_pos more, if_pos more, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    · rw [if_neg more, if_neg more, BitVec.add_assoc]
      rfl
  · exact finalCount.trans (congrArg (· - 1#64) countValue)

  · have afterWork : worked.readReg64 .x20 = remembered.readReg64 .x20 :=
      calls.keeps_reg 20 (by decide) (by decide)
    have afterRemember : remembered.readReg64 .x20 = swapped.readReg64 .x20 := by
      change (execute rememberBit swapped).readReg64 .x20 = _
      rw [remember, reg_advance]
      rfl
    exact ((latch_frame worked).regs 20 (by decide)).trans
      (afterWork.trans (afterRemember.trans
        ((passed.kept 20 (by decide) (by decide)).trans (swapMask_destination s i counter readable))))
  · intro program code
    obtain ⟨_, x, z⟩ := passed.swaps
    rw [finalMem]
    apply calls.image_kept
    rw [memBit]
    apply z.image_kept
    apply x.image_kept
    rwa [show masked.mem = s.mem from memory]
  · intro p slots outside
    obtain ⟨first, x, z⟩ := passed.swaps
    have maskedSP : masked.sp = s.sp := sp
    have firstSP : first.sp = s.sp := (x.effect.stack.trans (swapPrepared_stack 0 masked)).trans sp
    have rememberedSP : remembered.sp = s.sp := spBit.trans (passed.sp.trans sp)
    have firstCells := x.slot_frame p (by simpa only [maskedSP] using slots)
    have secondCells := z.slot_frame p (by simpa only [firstSP] using slots)
    have workCells := calls.slot_frame p (by simpa only [rememberedSP] using slots)
      (by simpa only [rememberedSP] using outside)
    rw [show masked.mem = s.mem from memory] at firstCells
    rw [memBit] at workCells
    rw [finalMem]
    exact workCells.trans (secondCells.trans firstCells)
  · intro j inside
    obtain ⟨first, x, z⟩ := passed.swaps
    have spX := x.effect.stack.trans (swapPrepared_stack 0 masked)
    have spZ := z.effect.stack.trans (swapPrepared_stack 1 first)
    have firstCells := x.scalar_cells j inside
    have secondCells := z.scalar_cells j inside
    have keptWork := calls.scalar_cells j inside
    rw [show masked.sp = s.sp from sp, show masked.mem = s.mem from memory] at firstCells
    rw [spX, show masked.sp = s.sp from sp] at secondCells
    rw [spBit, memBit, spZ, spX, show masked.sp = s.sp from sp] at keptWork
    rw [finalMem]
    exact keptWork.trans (secondCells.trans firstCells)

end Crypto.X25519.Ladder.ARM64
