import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64RoundEntry
import Proofs.SHA512Block.ScheduleFrame
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (messageSchedule roundConstant compress)
open Crypto.SHA512Block (extendMemorySchedule_outside extendMemorySchedule_read extendMemorySchedule_write)
open Crypto.SHA512Block.RISCV64 (StoredSchedule wordOffset schedulePrefix_size)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def scheduleCount : List Arm64.Instr := [.moveWide .W64 .MOVZ .x15 64#16 0]

theorem scheduleCount_decodes :
    checkStraightLine (routineImage ((Crypto.SHA512Blocks.Image.ARM64.drop 10).take 1)) 0 scheduleCount
      = true := by decide +kernel

def scheduleEntry (s : Arm64.State) := runDecoded scheduleCount (loadInputRun s 16)
def expandedSchedule (s : Arm64.State) := extendScheduleRun 64 (scheduleEntry s)
def roundsEntry (s : Arm64.State) := runDecoded roundSetup (expandedSchedule s)
def compressorDigest (s : Arm64.State) := feedRun (runGroups (roundsEntry s) 10) 4

structure CompressionInput (s : Arm64.State) : Prop where
  input : LoadInputGrant s
  base : s.readReg64 .x4 = s.sp
  scheduleRead : ∀ i : Fin 80, s.mem.canRead (s.sp + wordOffset i.val) 8 = true
  scheduleWrite : ∀ i : Fin 80, s.mem.canWrite (s.sp + wordOffset i.val) 8 = true
  hashAccess : FeedAccess s
  tableRead : ∀ i : Fin 80, s.mem.canRead (s.pc + 916#64 + wordOffset i.val) 8 = true
  constants : ∀ i : Fin 80, s.mem.read64 (s.pc + 916#64 + wordOffset i.val) = roundConstant i
  hashSeparate : ∀ p : BitVec 64, (p - hashAddress s).toNat < 64 → 640 ≤ (p - s.sp).toNat
  tableSeparate : ∀ p : BitVec 64, (p - (s.pc + 916#64)).toNat < 640 → 640 ≤ (p - s.sp).toNat

private theorem scheduleCount_effect (s : Arm64.State) :
    runDecoded scheduleCount s = (s.writeReg64 .x15 64#64).advancePC := rfl

attribute [local irreducible] loadInputRun

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem scheduleEntry_view (s : Arm64.State) (inv : CompressionInput s) :
    let out := scheduleEntry s
    out.readReg64 .x15 = 64#64 ∧ out.readReg64 .x4 = s.sp + 128#64 ∧
      out.mem = (loadInputRun s 16).mem ∧ out.sp = s.sp ∧ hashAddress out = hashAddress s ∧
      out.pc = s.pc + 24#64 := by
  let mid := loadInputRun s 16
  have loaded : LoadInputView s mid 16 := loadInputRun_effect s inv.input 16 (by decide)
  unfold scheduleEntry
  rw [scheduleCount_effect]
  refine ⟨rfl, ?_, rfl, loaded.stack, loaded.hash, ?_⟩
  · change mid.readReg64 .x4 = _
    rw [loaded.target, inv.base]
    rfl
  · change mid.pc + 4#64 = _
    rw [loaded.pc, if_pos rfl, BitVec.add_assoc]
    rfl

private theorem extensionAddress (p : BitVec 64) (i back : Nat) (bound : i < 64) (delta : back ≤ 16) :
    p + 128#64 + wordOffset i - wordOffset back = p + wordOffset (16 + i - back) := by
  have num : 8 * (16 + i - back) + 8 * back = 128 + 8 * i := by omega
  apply BitVec.sub_eq_iff_eq_add.mpr
  simp only [wordOffset, BitVec.add_assoc]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, num]

theorem schedule_ready (s : Arm64.State) (inv : CompressionInput s) :
    ScheduleAccess (scheduleEntry s) 64 := by
  let pre := scheduleEntry s
  have entry := scheduleEntry_view s inv
  have loaded := loadInputRun_effect s inv.input 16 (by decide)
  have permissions (k : Fin 80) :
      pre.mem.canRead (s.sp + wordOffset k.val) 8 = true ∧
      pre.mem.canWrite (s.sp + wordOffset k.val) 8 = true := by
    rw [show pre.mem = _ from entry.2.2.1, loaded.memory]
    exact ⟨writeWords_canRead _ _ _ _ _ _ (inv.scheduleRead k),
      by rw [writeWords_canWrite]; exact inv.scheduleWrite k⟩
  constructor
  intro i
  change pre.mem.canRead (scheduleCursor pre + wordOffset i.val - 16#64) 8 = true ∧ _
  have cursor : scheduleCursor pre = s.sp + 128#64 := entry.2.1
  rw [cursor]
  have convert (back : Nat) (fit : back ≤ 16) :
      pre.mem.canRead (s.sp + 128#64 + wordOffset i.val - wordOffset back) 8 = true := by
    rw [extensionAddress _ _ _ i.isLt fit]
    exact (permissions ⟨16 + i.val - back, by have := i.isLt; omega⟩).1
  have dest : s.sp + 128#64 + wordOffset i.val = s.sp + wordOffset (16 + i.val) := by
    simp only [wordOffset, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨convert 2 (by decide), convert 15 (by decide), convert 7 (by decide), convert 16 (by decide), ?_⟩
  rw [dest]
  exact (permissions ⟨16 + i.val, by have := i.isLt; omega⟩).2

theorem expandedSchedule_view (s : Arm64.State) (inv : CompressionInput s) :
    ScheduleLoopView (scheduleEntry s) (expandedSchedule s) 64 :=
  extendScheduleRun_effect 64 _ (by decide) (scheduleEntry_view s inv).1 (schedule_ready s inv)

private theorem preservedCell (s : Arm64.State) (inv : CompressionInput s) (p : BitVec 64)
    (outside : 640 ≤ (p - s.sp).toNat) : (expandedSchedule s).mem.cells p = s.mem.cells p := by
  have view := expandedSchedule_view s inv
  have before := scheduleEntry_view s inv
  have loaded := loadInputRun_effect s inv.input 16 (by decide)
  rw [view.memory, show scheduleCursor (scheduleEntry s) = _ from before.2.1]
  have offset : (p - (s.sp + 128#64)).toNat = (p - s.sp).toNat - 128 := by
    rw [← BitVec.sub_sub]
    exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ _; omega)
  have after : 8 * 64 ≤ (p - (s.sp + 128#64)).toNat := by rw [offset]; omega
  rw [extendMemorySchedule_outside _ _ _ (by decide) p after, before.2.2.1, loaded.memory, inv.base]
  exact writeWords_outside _ _ _ 16 p (by omega)

private theorem preservedWord (s : Arm64.State) (inv : CompressionInput s) (base : BitVec 64)
    (n i : Nat) (bound : 8 * (i + 1) ≤ n) (fit : n < 2^64)
    (outside : ∀ p, (p - base).toNat < n → 640 ≤ (p - s.sp).toNat) :
    (expandedSchedule s).mem.read64 (base + wordOffset i) = s.mem.read64 (base + wordOffset i) := by
  apply read64_eq_of_cells
  intro j
  apply preservedCell s inv
  apply outside
  rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel, wordOffset, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  have := j.isLt
  omega

theorem expanded_read (s : Arm64.State) (inv : CompressionInput s) (p : BitVec 64)
    (read : s.mem.canRead p 8 = true) : (expandedSchedule s).mem.canRead p 8 = true := by
  rw [(expandedSchedule_view s inv).memory]
  apply extendMemorySchedule_read
  rw [(scheduleEntry_view s inv).2.2.1, (loadInputRun_effect s inv.input 16 (by decide)).memory]
  exact writeWords_canRead _ _ _ _ _ _ read

theorem expanded_write (s : Arm64.State) (inv : CompressionInput s) (p : BitVec 64)
    (write : s.mem.canWrite p 8 = true) : (expandedSchedule s).mem.canWrite p 8 = true := by
  rw [(expandedSchedule_view s inv).memory]
  apply extendMemorySchedule_write
  rw [(scheduleEntry_view s inv).2.2.1, (loadInputRun_effect s inv.input 16 (by decide)).memory, writeWords_canWrite]
  exact write

theorem setupReady (s : Arm64.State) (inv : CompressionInput s) :
    RoundSetupView (expandedSchedule s) (roundsEntry s) := by
  apply roundSetup_effect
  intro i
  have h : hashAddress (expandedSchedule s) = hashAddress s :=
    (expandedSchedule_view s inv).frame.hash.trans (scheduleEntry_view s inv).2.2.2.2.1
  rw [h]
  exact expanded_read s inv _ (inv.hashAccess.read i)

private theorem workingHash_congr (s t : Arm64.State)
    (words : ∀ i < 8, digestWord t i = digestWord s i) : inputHash t = inputHash s := by
  simp only [inputHash, words 0 (by decide), words 1 (by decide), words 2 (by decide),
    words 3 (by decide), words 4 (by decide), words 5 (by decide), words 6 (by decide), words 7 (by decide)]

private theorem expandedSchedule_reference (s : Arm64.State) (inv : CompressionInput s) :
    StoredSchedule (expandedSchedule s).mem s.sp (messageSchedule (initialBlock s)) := by
  have view := scheduleEntry_view s inv
  apply schedule80_reference _ _ _ view.2.1 view.1 (schedule_ready s inv)
  rw [view.2.2.1, ← inv.base]
  exact loadInputRun_reference s inv.input

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem compressorDigest_reference (s : Arm64.State) (inv : CompressionInput s) (i : Fin 8) :
    (compressorDigest s).mem.read64 (hashAddress s + wordOffset i.val) =
      (compress (initialBlock s) (inputHash s)).words.get i := by
  let round := roundsEntry s
  let mid := expandedSchedule s
  have early := scheduleEntry_view s inv
  have extend := expandedSchedule_view s inv
  have setup : RoundSetupView mid round := setupReady s inv
  have hashStart : hashAddress mid = hashAddress s := extend.frame.hash.trans early.2.2.2.2.1
  have hashFinal : hashAddress round = hashAddress s := setup.hashPtr.trans hashStart
  have stack : round.readReg64 .x4 = s.sp := setup.schedule.trans (extend.frame.stack.trans early.2.2.2.1)
  have tableBase : round.readReg64 .x3 = s.pc + 916#64 := by
    rw [setup.table, show mid.pc = _ from extend.pc, early.2.2.2.2.2, if_neg (by decide : 64 ≠ 0),
      BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
    rfl
  have scheduleData (j : Fin 80) : round.mem.read64 (round.readReg64 .x4 + wordOffset j.val) =
      (messageSchedule (initialBlock s))[j.val]! := by
    rw [setup.memory, stack]
    apply expandedSchedule_reference s inv
    rw [show (messageSchedule (initialBlock s)).size = 80 from schedulePrefix_size _ 64]
    exact j.isLt
  have tableData (j : Fin 80) :
      round.mem.read64 (round.readReg64 .x3 + wordOffset j.val) = roundConstant j := by
    rw [setup.memory, tableBase,
      show mid.mem.read64 (s.pc + 916#64 + wordOffset j.val) = _ from
        preservedWord s inv _ 640 _ (by have := j.isLt; omega) (by decide) inv.tableSeparate]
    exact inv.constants j
  have grants : RoundsReadAccess round := by
    constructor <;> intro j
    · rw [setup.memory, tableBase]
      exact expanded_read s inv _ (inv.tableRead j)
    · rw [setup.memory, stack]
      exact expanded_read s inv _ (inv.scheduleRead j)
  have feedAccess : FeedAccess round := by
    constructor <;> intro j
    · rw [hashFinal, setup.memory]
      exact expanded_read s inv _ (inv.hashAccess.read j)
    · rw [hashFinal, setup.memory]
      exact expanded_write s inv _ (inv.hashAccess.write j)
  have hashMid : inputHash mid = inputHash s := by
    apply workingHash_congr
    intro j hj
    rw [digestWord, digestWord, hashStart]
    exact preservedWord s inv (hashAddress s) 64 j (by omega) (by decide) inv.hashSeparate
  have hashRound : inputHash round = inputHash s := by
    apply (workingHash_congr mid round ?_).trans hashMid
    intro j _
    rw [digestWord, digestWord, hashFinal, hashStart, setup.memory]
  have loaded : workingState round = inputHash round := (setup.hash.trans hashMid).trans hashRound.symm
  have digest := digestAfterRounds round (initialBlock s) grants feedAccess setup.counter scheduleData tableData loaded i
  rw [hashFinal, hashRound] at digest
  exact digest

structure CompressorProgress (s out : Arm64.State) : Prop where
  context : hashAddress out = hashAddress s
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + 892#64
  preserved : ∀ p, 640 ≤ (p - s.sp).toNat → 64 ≤ (p - hashAddress s).toNat →
    out.mem.cells p = s.mem.cells p

theorem compressorDigest_control (s : Arm64.State) (inv : CompressionInput s) :
    CompressorProgress s (compressorDigest s) := by
  let rounds := runGroups (roundsEntry s) 10
  have early := scheduleEntry_view s inv
  have extend := expandedSchedule_view s inv
  have setup := setupReady s inv
  have base : hashAddress (roundsEntry s) = hashAddress s :=
    setup.hashPtr.trans (extend.frame.hash.trans early.2.2.2.2.1)
  have addr : (roundsEntry s).readReg64 .x3 = s.pc + 916#64 := by
    rw [setup.table, extend.pc, early.2.2.2.2.2, if_neg (by decide : 64 ≠ 0),
      BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
    rfl
  have stack : (roundsEntry s).readReg64 .x4 = s.sp :=
    setup.schedule.trans (extend.frame.stack.trans early.2.2.2.1)
  have grants : RoundsReadAccess (roundsEntry s) := by
    constructor <;> intro j
    · rw [setup.memory, addr]
      exact expanded_read s inv _ (inv.tableRead j)
    · rw [setup.memory, stack]
      exact expanded_read s inv _ (inv.scheduleRead j)
  have group := runGroups_effect (roundsEntry s) grants setup.counter 10 (by decide)
  have hashRound : hashAddress rounds = hashAddress s := group.context.trans base
  have before : FeedAccess rounds := by
    constructor <;> intro i
    · rw [hashRound, show rounds.mem = _ from group.memory, setup.memory]
      exact expanded_read s inv _ (inv.hashAccess.read i)
    · rw [hashRound, show rounds.mem = _ from group.memory, setup.memory]
      exact expanded_write s inv _ (inv.hashAccess.write i)
  have feed := feedRun_effect rounds before 4 (by decide)
  have loaded := loadInputRun_effect s inv.input 16 (by decide)
  have blocksAfterSet : (scheduleEntry s).readReg64 .x2 = s.readReg64 .x2 := by
    unfold scheduleEntry
    rw [scheduleCount_effect]
    exact loaded.blocks
  have setupBlocks : (roundsEntry s).readReg64 .x2 = (expandedSchedule s).readReg64 .x2 := by
    unfold roundsEntry roundSetup
    have frame := Crypto.AES128CTR.ARM64.decoded_register_frame (fun n => n == 2)
      ((List.range 4).map loadHashPair ++ roundSetupTail) (expandedSchedule s) (by decide +kernel)
    exact frame.regs 2#5 (by decide)
  refine ⟨feed.hashPtr.trans hashRound, feed.counter.trans (group.blocks.trans
    (setupBlocks.trans (extend.frame.blocks.trans blocksAfterSet))),
    feed.stack.trans (group.stack.trans (setup.stack.trans (extend.frame.stack.trans early.2.2.2.1))),
    feed.status.trans (group.status.trans (setup.status.trans (extend.status.trans loaded.status))), ?_, ?_⟩
  · rw [compressorDigest, feed.pc, show rounds.pc = _ from group.pc, setup.pc, extend.pc, early.2.2.2.2.2]
    simp only [if_neg (by decide : ¬ 10 < 10), if_neg (by decide : 64 ≠ 0), BitVec.add_assoc]
    rfl
  · intro p frame digest
    have writes : (compressorDigest s).mem.cells p = rounds.mem.cells p := by
      unfold compressorDigest
      rw [feed.memory]
      apply writeWords_outside
      rw [hashRound]
      exact digest
    rw [writes, show rounds.mem = _ from group.memory, setup.memory]
    exact preservedCell s inv p frame

end Crypto.SHA512Block.ARM64
