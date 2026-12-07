import Proofs.SHA512Blocks.RISCV64OrdinaryBlockInput
import Proofs.SHA512Blocks.RISCV64OrdinaryTailRestore

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (runTailCopy_result tailCopySetup_effect)
open Crypto.Poly1305.RISCV64
open Crypto.Reference.SHA512Blocks (readBlocks_length)

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem fullCompressorKeepsSaved {base : Addr} (c : Invocation base) (b : Addr)
    (argAway : 8 ≤ (b - (c.view.reg 2#5 - 432#64 + 104#64)).toNat)
    (countAway : 8 ≤ (b - (c.view.reg 2#5 - 320#64 + 64#64)).toNat) :
    (fullEntry (updateEntry c.view)).mem.cells b = c.updateSaved.mem.cells b := by
  let s := c.view
  let up := updateEntry s
  let site := fullPrepared up
  generalize active : fullEntry (updateEntry c.view) = core
  have countWord : c.updateSaved.mem.read64 (c.updateSaved.reg 11#5 + 16#64) =
      BitVec.ofNat 64 c.message.bytes.size := (ordinarySavedEncoding c).count
  have descriptorRun := descriptorEffect c.updateSaved _ (ordinarySavedCount c) countWord
  have slot : site.reg 2#5 = s.reg 2#5 - 432#64 :=
    (bufferEffect (gated up)).2.1.trans (ordinaryUpdateGate_view c).stack
  have desc : c.updateSaved.reg 10#5 + 64#64 = s.reg 2#5 - 320#64 + 64#64 :=
    congrArg (· + 64#64) (ordinarySavedRegs c).2.1
  let arg := site.reg 2#5 + 104#64
  have argAt : arg = s.reg 2#5 - 432#64 + 104#64 := congrArg (· + 104#64) slot
  have argGap : 8 ≤ (b - arg).toNat := (congrArg (fun p => 8 ≤ (b - p).toNat) argAt).mpr argAway
  have native : (fullEntry (updateEntry c.view)).mem = site.mem.write64 arg (site.reg 12#5) := directMemory site
  have launchMemory : core.mem = site.mem.write64 arg (site.reg 12#5) :=
    (congrArg CPU.mem active).symm.trans native
  have wrote : core.mem.cells b = site.mem.cells b :=
    (congrArg (fun m : Arm64.Memory => m.cells b) launchMemory).trans
      (preservesOtherWord site.mem arg (site.reg 12#5) b argGap)
  have preCall : site.mem = (described up).mem :=
    (bufferEffect (gated up)).2.2.2.2.2.trans (gateEffect (described up)).2.2.2.2.2.1
  let countSlot := c.updateSaved.reg 10#5 + 64#64
  let length := BitVec.ofNat 64 c.message.bytes.size
  have countGap : 8 ≤ (b - countSlot).toNat := (congrArg (fun p => 8 ≤ (b - p).toNat) desc).mpr countAway
  have writtenCount : (described up).mem = c.updateSaved.mem.write64 countSlot length :=
    descriptorRun.2.2.2.2.2
  have descKept : (described up).mem.cells b = c.updateSaved.mem.cells b :=
    (congrArg (fun m : Arm64.Memory => m.cells b) writtenCount).trans
      (preservesOtherWord c.updateSaved.mem countSlot length b countGap)
  exact wrote.trans ((congrArg (fun m : Arm64.Memory => m.cells b) preCall).trans descKept)

private theorem selectBlocksEmpty (up : CPU) (h : fullCount up = 0#64) :
    afterBlocks up = gated up := if_pos h

private theorem selectBlocksActive (up : CPU) (h : fullCount up ≠ 0#64) :
    afterBlocks up = returned (fullEntry up) (fullCount up).toNat := if_neg h

private theorem keepWrittenCell (after old : Arm64.Memory) (p w value : Addr)
    (step : after = old.write64 w value) (away : 8 ≤ (p - w).toNat) :
    after.cells p = old.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) step).trans (preservesOtherWord old w value p away)

private theorem countEncoding (n : Addr) (k : Nat) (size : k = n.toNat) :
    n = BitVec.ofNat 64 k := by
  subst k
  exact (BitVec.ofNat_toNat 64 n).symm

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
theorem gateKeepsSaved {base : Addr} (c : Invocation base) (b : Addr)
    (countAway : 8 ≤ (b - (c.view.reg 2#5 - 320#64 + 64#64)).toNat) :
    (gated (updateEntry c.view)).mem.cells b = c.updateSaved.mem.cells b := by
  let up := updateEntry c.view
  generalize native : gated (updateEntry c.view) = leaf
  have descriptor := descriptorEffect c.updateSaved _ (ordinarySavedCount c) (ordinarySavedEncoding c).count
  have count := congrArg (· + 64#64) (ordinarySavedRegs c).2.1
  have step : (gated up).mem = c.updateSaved.mem.write64 (c.updateSaved.reg 10#5 + 64#64)
      (BitVec.ofNat 64 c.message.bytes.size) :=
    (gateEffect (described up)).2.2.2.2.2.1.trans descriptor.2.2.2.2.2
  have leafMemory : leaf.mem = c.updateSaved.mem.write64 (c.updateSaved.reg 10#5 + 64#64)
      (BitVec.ofNat 64 c.message.bytes.size) := (congrArg CPU.mem native).symm.trans step
  exact keepWrittenCell leaf.mem c.updateSaved.mem b _ _ leafMemory
    ((congrArg (fun q : Addr => 8 ≤ (b - q).toNat) count).mpr countAway)


theorem subcallKeepsOutside {core : CPU} {n : Addr} (admitted : Subcall core n)
    (p : Addr) (frame : outsideFrame core p) (digest : 64 ≤ (p - core.reg 10#5).toNat) :
    (returned core n.toNat).mem.cells p = core.mem.cells p := by
  let blocks := argumentBlocks (snapshot core n)
  have size : blocks.length = n.toNat := readBlocks_length _ _
  have fits : blocks.length < 2^64 := size.symm ▸ n.isLt
  have count : (Crypto.SHA512Blocks.RISCV64.gated core).reg 12#5 = BitVec.ofNat 64 blocks.length :=
    (gated_value core admitted.operands.countApart).trans (admitted.countWord.trans (countEncoding n blocks.length size))
  exact size ▸ runCompressor_outside core blocks fits (admitted_inputs admitted.operands) count p frame digest

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3300000 in
private theorem activeKeepsSaved {base : Addr} (c : Invocation base) (b : Addr)
    (empty : fullCount (updateEntry c.view) ≠ 0#64)
    (argAway : 8 ≤ (b - (c.view.reg 2#5 - 432#64 + 104#64)).toNat)
    (countAway : 8 ≤ (b - (c.view.reg 2#5 - 320#64 + 64#64)).toNat)
    (frameAway : 752 ≤ (b - (c.view.reg 2#5 - 1184#64)).toNat)
    (stateAway : 64 ≤ (b - (c.view.reg 2#5 - 320#64)).toNat) :
    (returned (fullEntry (updateEntry c.view)) (fullCount (updateEntry c.view)).toNat).mem.cells b =
      c.updateSaved.mem.cells b := by
  let core := fullEntry (updateEntry c.view)
  have launch := ordinaryBlockDispatch c empty
  have sub := ordinaryBlockSubcall c empty
  have stack : localBase core = c.view.reg 2#5 - 1184#64 := by
    unfold localBase reservedStack
    rw [show core.reg 2#5 = _ from launch.stack, BitVec.sub_sub]
    rfl
  have inside : outsideFrame core b := by
    unfold outsideFrame
    rw [stack]
    exact frameAway
  have away := (congrArg (fun q : Addr => 64 ≤ (b - q).toNat) launch.context).mpr stateAway
  have kept := subcallKeepsOutside sub b inside away
  have previous := fullCompressorKeepsSaved c b argAway countAway
  exact kept.trans previous


set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem afterBlockKeepsSaved {base : Addr} (c : Invocation base) (b : Addr)
    (argAway : 8 ≤ (b - (c.view.reg 2#5 - 432#64 + 104#64)).toNat)
    (countAway : 8 ≤ (b - (c.view.reg 2#5 - 320#64 + 64#64)).toNat)
    (frameAway : 752 ≤ (b - (c.view.reg 2#5 - 1184#64)).toNat)
    (stateAway : 64 ≤ (b - (c.view.reg 2#5 - 320#64)).toNat) :
    (afterBlocks (updateEntry c.view)).mem.cells b = c.updateSaved.mem.cells b := by
  by_cases empty : fullCount (updateEntry c.view) = 0#64
  · exact (congrArg (fun u : CPU => u.mem.cells b) (selectBlocksEmpty (updateEntry c.view) empty)).trans
      (gateKeepsSaved c b countAway)
  · exact (congrArg (fun u : CPU => u.mem.cells b) (selectBlocksActive (updateEntry c.view) empty)).trans
      (activeKeepsSaved c b empty argAway countAway frameAway stateAway)

private theorem updateSlotGaps (sp : Addr) (i : Fin 13) (j : Fin 8) :
    let p := sp - 432#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 432#64 + 104#64)).toNat ∧
      8 ≤ (p - (sp - 320#64 + 64#64)).toNat ∧
      752 ≤ (p - (sp - 1184#64)).toNat ∧
      64 ≤ (p - (sp - 320#64)).toNat ∧
      128 ≤ (p - (sp - 320#64 + 72#64)).toNat := by
  have cancel (p a b : Addr) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [wordOffset, BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

private theorem word_kept_at_slot {x y : Arm64.Memory} (sp : Addr) (i : Fin 13)
    (same : ∀ b : Addr,
      8 ≤ (b - (sp - 432#64 + 104#64)).toNat →
      8 ≤ (b - (sp - 320#64 + 64#64)).toNat →
      752 ≤ (b - (sp - 1184#64)).toNat →
      64 ≤ (b - (sp - 320#64)).toNat → x.cells b = y.cells b) :
    let p := sp - 432#64 + wordOffset i.val
    x.read64 p = y.read64 p := by
  let p := sp - 432#64 + wordOffset i.val
  apply read64_eq_of_cells p
  intro j
  have g := updateSlotGaps sp i j
  exact same _ g.1 g.2.1 g.2.2.1 g.2.2.2.1

set_option maxRecDepth 8192 in
private theorem afterBlockSavedSlot {base : Addr} (c : Invocation base) (i : Fin 13) :
    let p := c.view.reg 2#5 - 432#64 + wordOffset i.val
    (afterBlocks (updateEntry c.view)).mem.read64 p = c.updateSaved.mem.read64 p :=
  @word_kept_at_slot (afterBlocks (updateEntry c.view)).mem c.updateSaved.mem
    (c.view.reg 2#5) i (afterBlockKeepsSaved c)

set_option maxRecDepth 8192 in
theorem tailStatusKeepsWord {base : Addr} {before : CPU} {n : Nat}
    (setup : TailCopyMemory base (tailStart before) n) (p input : Addr)
    (gap : ∀ j : Fin 8, n ≤ (p + BitVec.ofNat 64 j.val - (tailStart before).reg 7#5).toNat)
    (initial : before.mem.read64 p = input) :
    (tailStatus before n).mem.read64 p = input := by
  let start := tailStart before
  let copied := runSeedCopy start n
  let endState := tailEnd before n
  let status := tailStatus before n
  have view := runTailCopy_result start n setup.fit setup.count setup.separate n (Nat.le_refl _)
  have zero : copied.reg 6#5 = 0#64 := view.count.trans (by rw [Nat.sub_self])
  have guard := congrArg CPU.mem (seedCopyGuard_out copied zero)
  have done : endState.mem = copied.mem := guard
  have mem : status.mem = copied.mem := (seedFinalizeStatus_effect endState).2.2.1.trans done
  have copiedWord : copied.mem.read64 p = start.mem.read64 p :=
    read64_eq_of_cells p (fun j => view.outside (p + BitVec.ofNat 64 j.val) (gap j))
  exact (congrArg (fun m : Arm64.Memory => m.read64 p) mem).trans
    (copiedWord.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) (tailCopySetup_effect before).memory).trans initial))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem ordinaryTailSavedSlot {base : Addr} (c : Invocation base) (i : Fin 13) :
    let before := afterBlocks (updateEntry c.view)
    let closing := tailStatus before (tailLength c)
    closing.mem.read64 (c.view.reg 2#5 - 432#64 + wordOffset i.val) =
      (updateEntry c.view).reg (frameSlot i.val).register := by
  let up := updateEntry c.view
  let before := afterBlocks up
  let start := tailStart before
  let n := tailLength c
  let p := c.view.reg 2#5 - 432#64 + wordOffset i.val
  have setup := ordinaryTailSetup c
  have target : start.reg 7#5 = c.view.reg 2#5 - 320#64 + 72#64 :=
    (tailCopySetup_effect before).destination.trans (congrArg (· + 72#64) (ordinaryTailEntry c).context)
  have slot : savedBase up = c.view.reg 2#5 - 432#64 := by
    unfold savedBase
    rw [show up.reg 2#5 = _ from (ordinaryUpdateCursor c).2.2.1, BitVec.sub_sub]
    rfl
  have saved : c.updateSaved.mem.read64 p = up.reg (frameSlot i.val).register :=
    (congrArg (fun q => c.updateSaved.mem.read64 (q + wordOffset i.val)) slot).symm.trans (caller_enter_saved up 0 i)
  have previousWord : before.mem.read64 p = c.updateSaved.mem.read64 p :=
    afterBlockSavedSlot c i
  have word : before.mem.read64 p = up.reg (frameSlot i.val).register :=
    Eq.trans previousWord saved
  have gap (j : Fin 8) : n ≤ (p + BitVec.ofNat 64 j.val - start.reg 7#5).toNat :=
    setup.memory.fit.trans ((congrArg (fun q : Addr => 128 ≤ (p + BitVec.ofNat 64 j.val - q).toNat) target).mpr
      (updateSlotGaps (c.view.reg 2#5) i j).2.2.2.2)
  exact tailStatusKeepsWord (before := before) (n := n) setup.memory p _ gap word

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem returnedSlot {base : Addr} (c : Invocation base) (i : Fin 13) :
    let up := updateEntry c.view
    let out := tailReturned (afterBlocks up) (tailLength c)
    out.reg (frameSlot i.val).register = up.reg (frameSlot i.val).register := by
  let up := updateEntry c.view
  let body := afterBlocks up
  let n := tailLength c
  let status := tailStatus body n
  have indexed : frameSlot i.val ∈ frameSlots := by
    rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  have stack : status.reg 2#5 = c.view.reg 2#5 - 432#64 :=
    (seedFinalizeStatus_effect (tailEnd body n)).2.1.trans ((copyReturnGeometry c).2.trans (by
      change c.view.reg 2#5 - 1184#64 + 752#64 = c.view.reg 2#5 - 432#64
      rw [BitVec.sub_eq_add_neg (c.view.reg 2#5) 1184#64, BitVec.sub_eq_add_neg (c.view.reg 2#5) 432#64, BitVec.add_assoc]
      rfl))
  have address : frameSlotAddress 0 status (frameSlot i.val) = c.view.reg 2#5 - 432#64 + wordOffset i.val := by
    rw [frameSlotAddress, savedOffset, frameSlot_index i, Nat.zero_add, stack, wordOffset]
  change (execute (callerLeave 0) status).reg (frameSlot i.val).register = _
  exact (caller_return_slot 0 status _ indexed).trans
    ((congrArg status.mem.read64 address).trans (ordinaryTailSavedSlot c i))

structure OrdinaryUpdateResult (base : Addr) (c : Invocation base) : Prop where
  pc : (tailReturned (afterBlocks (updateEntry c.view)) (tailLength c)).pc = base + 46#64
  stack : (tailReturned (afterBlocks (updateEntry c.view)) (tailLength c)).reg 2#5 = c.view.reg 2#5 - 320#64
  status : (tailReturned (afterBlocks (updateEntry c.view)) (tailLength c)).reg 10#5 = 0#64
  saved : ∀ i : Fin 13, (tailReturned (afterBlocks (updateEntry c.view)) (tailLength c)).reg
    (frameSlot i.val).register = (updateEntry c.view).reg (frameSlot i.val).register

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem ordinaryUpdateResult {base : Addr} (c : Invocation base) : OrdinaryUpdateResult base c := by
  let up := updateEntry c.view
  let body := afterBlocks up
  let n := tailLength c
  let status := tailStatus body n
  have stack : status.reg 2#5 = c.view.reg 2#5 - 432#64 :=
    (seedFinalizeStatus_effect (tailEnd body n)).2.1.trans ((copyReturnGeometry c).2.trans (by
      change c.view.reg 2#5 - 1184#64 + 752#64 = c.view.reg 2#5 - 432#64
      rw [BitVec.sub_eq_add_neg (c.view.reg 2#5) 1184#64, BitVec.sub_eq_add_neg (c.view.reg 2#5) 432#64, BitVec.add_assoc]
      rfl))
  have linkAddress : status.reg 2#5 + BitVec.ofNat 64 0 =
      c.view.reg 2#5 - 432#64 + wordOffset 0 := by rw [stack]; rfl
  have word : status.mem.read64 (status.reg 2#5 + BitVec.ofNat 64 0) = base + 46#64 :=
    (congrArg status.mem.read64 linkAddress).trans
      ((ordinaryTailSavedSlot c ⟨0, by decide⟩).trans (ordinaryUpdateCursor c).2.1)
  have evenBase : base.toNat % 2 = 0 := by have := c.caller.imageAligned; omega
  have even := Crypto.Ed25519.PublicKey.RISCV64.forwardEven base 46 evenBase (by decide)
  have returnPC := (caller_return_pc 0 status).trans
    ((congrArg (fun p : Addr => p &&& ~~~(1#64)) word).trans (align_link _ even))
  have outerStack : status.reg 2#5 + BitVec.ofNat 64 (0 + 112) = c.view.reg 2#5 - 320#64 := by
    rw [stack, BitVec.sub_eq_add_neg (c.view.reg 2#5) 432#64,
      BitVec.sub_eq_add_neg (c.view.reg 2#5) 320#64, BitVec.add_assoc]
    rfl
  exact ⟨returnPC, (caller_return_stack 0 status).trans outerStack,
    (callerLeave_keeps_status status 0).trans (seedFinalizeStatus_effect (tailEnd body n)).1, returnedSlot c⟩

end Crypto.SHA512Blocks.RISCV64.Caller
