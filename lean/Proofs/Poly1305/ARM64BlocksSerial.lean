import Proofs.Poly1305.ARM64BlockLoop
import Proofs.Poly1305.Tag
import Proofs.HMACSHA256.ARM64FinishResources

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def stackFloor (s : Arm64.State) : Word := s.sp - 16#64

structure BlocksEntry (s : Arm64.State) (pad : Bool) : Prop where
  stateMemory : BlocksState s
  padBit : blocksPadWord s = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator s.mem (s.readReg64 .x0) < 4 * radix ^ 2 + radix
  lowKey : (limb s 3).toNat < 2 ^ 60
  highKey : (limb s 4).toNat < 2 ^ 60
  keyAligned : (limb s 4).toNat % 4 = 0
  scale : (limb s 5).toNat = (limb s 4).toNat + (limb s 4).toNat / 4
  scratchRead : ∀ i w, i + w ≤ 16 → s.mem.canRead (stackFloor s + BitVec.ofNat 64 i) w = true
  scratchWrite : ∀ i w, i + w ≤ 16 → s.mem.canWrite (stackFloor s + BitVec.ofNat 64 i) w = true
  sourceRead : ∀ i w, i + w ≤ blocksInputCount s → s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 i) w = true
  sourceScratch : ∀ i < blocksInputCount s, 16 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 i - stackFloor s).toNat
  stateScratch : ∀ i < 64, 16 ≤ (s.readReg64 .x0 + BitVec.ofNat 64 i - stackFloor s).toNat

def leaveBlocks : List Arm64.Instr := blocksGuard.take 1 ++ blocksFinish

def blocksPath (n : Nat) : List Arm64.Instr := blocksEnter ++ blockLoop n ++ leaveBlocks

private theorem enter_checked : checkStraightLine blocksImage 0 blocksEnter = true := by decide +kernel
private theorem zero_checked : checkStraightLine blocksImage 24 (blocksGuard.take 1) = true := by decide +kernel
private theorem finish_checked : checkStraightLine blocksImage 204 blocksFinish = true := by decide +kernel

theorem blocks_path_allowed (n : Nat) : (blocksPath n).all localInstruction = true := by
  simp [blocksPath, leaveBlocks, block_loop_allowed, checkStraightLine_permitted enter_checked,
    checkStraightLine_permitted zero_checked, checkStraightLine_permitted finish_checked]

theorem blocks_path_bound (n : Nat) : (blocksPath n).length ≤ 90 * n + 12 := by
  have front : blocksEnter.length = 6 := by decide +kernel
  have back : leaveBlocks.length = 6 := by decide +kernel
  have bound := block_loop_bound n
  simp only [blocksPath, List.length_append, front, back]
  omega

def accDigit (s : Arm64.State) (i : Nat) : Word :=
  if i = 0 then s.readReg64 .x4 else if i = 1 then s.readReg64 .x5 else s.readReg64 .x6

structure BlocksSerial (before after : Arm64.State) (pad : Bool) : Prop where
  exactAccumulator : stateAccumulator after.mem (before.readReg64 .x0) =
    nativeAbsorb (limb before 3).toNat (limb before 4).toNat
      (stateAccumulator before.mem (before.readReg64 .x0))
      (messageChunks (messageAt before.mem (before.readReg64 .x1) (blocksInputCount before))) pad
  reference : stateAccumulator after.mem (before.readReg64 .x0) % modulus =
    absorb (packWords (limb before 3) (limb before 4)) (stateAccumulator before.mem (before.readReg64 .x0))
      (paddedBlocks (messageAt before.mem (before.readReg64 .x1) (blocksInputCount before)) pad) % modulus
  reduced : stateAccumulator after.mem (before.readReg64 .x0) < 4 * radix ^ 2 + radix
  returns : after.pc = before.readReg64 .lr
  status : after.readReg64 .x0 = 0#64
  stack : after.sp = before.sp
  running : after.status = .Running
  frame : ∀ p, 16 ≤ (p - stackFloor before).toNat → 24 ≤ (p - before.readReg64 .x0).toNat →
    after.mem.cells p = before.mem.cells p

attribute [local irreducible] blocksEnter blocksFinish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8200000 in
theorem run_blocks {base : Word} (s : Arm64.State) (pad : Bool)
    (pc : s.pc = base) (code : (blocksImage base).CodeLoaded s.mem) (running : s.status = .Running)
    (entry : BlocksEntry s pad) :
    ∃ out events, Replay (blocksImage base) s (blocksPath (blocksInputCount s)) events out ∧ BlocksSerial s out pad := by
  let start := runDecoded blocksEnter s
  obtain ⟨a0, a1, a2, r0, r1, scale, padding, state, source, count, link, stack, memory, startPC, live⟩ :=
    enter_blocks s entry.stateMemory
  have entered : start.pc = base + 24#64 := by rw [startPC, pc]
  have awake : start.status = .Running := live.trans running
  have startCount : remaining start = blocksInputCount s := congrArg BitVec.toNat count
  have startAcc : blockAccumulator start = stateAccumulator s.mem (s.readReg64 .x0) := by
    unfold blockAccumulator stateAccumulator
    rw [a0, a1, a2]
    simp [limb]
  have refs : BlockRegisters start pad := by
    refine ⟨?_, ?_, ?_, padding.trans entry.padBit, ?_⟩
    · rw [r0]; exact entry.lowKey
    · rw [r1]; exact entry.highKey
    · rw [scale, r1]; exact entry.scale
    · rw [startAcc]; exact entry.reduced
  have access : CycleGrants start := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [stack]
      simp [Crypto.HMACSHA256.ARM64.stack_mask _ entry.stateMemory.frame]
    · intro i w hi
      rw [memory, stack]
      exact entry.scratchRead i w hi
    · intro i w hi
      rw [memory, stack]
      exact entry.scratchWrite i w hi
    · intro i w hi
      rw [memory, source]
      exact entry.sourceRead i w (startCount ▸ hi)
    · intro i hi
      rw [source, stack]
      exact entry.sourceScratch i (startCount ▸ hi)
  obtain ⟨first, prologue⟩ := fragment_replay enter_checked (by simpa using pc) code awake
  have startCode : (blocksImage base).CodeLoaded start.mem := by rwa [memory]
  obtain ⟨mid, loopTrace, loop, midPC, midCode, result⟩ :=
    run_block_loop (blocksInputCount s) start pad startCount entered startCode awake (fun _ => access) refs
  have empty : mid.readReg64 .x2 = 0#64 := BitVec.eq_of_toNat_eq result.count
  let leave := runDecoded (blocksGuard.take 1) mid
  have stopped : leave = mid.setPC (mid.pc + 180#64) := blocks_zero mid empty
  have leavePC : leave.pc = base + 204#64 := by
    rw [stopped]
    change mid.pc + 180#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  have leaveCode : (blocksImage base).CodeLoaded leave.mem := by rw [stopped]; exact midCode
  have leaveLive : leave.status = .Running := by rw [stopped]; exact loop.done_running
  obtain ⟨branchTrace, branch⟩ := fragment_replay zero_checked midPC midCode leaveLive
  let p := s.readReg64 .x0
  have leaveState : leave.readReg64 .x0 = p := by rw [stopped]; exact result.state.trans state
  have wrote (i : Nat) (hi : i < 3) : leave.mem.canWrite (p + BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [stopped]
    change mid.mem.canWrite _ _ = _
    rw [result.canWrite, memory]
    exact entry.stateMemory.writeWords i hi
  let out := runDecoded blocksFinish leave
  obtain ⟨written, finalSP, finalPC, finalStatus, status⟩ := finish_blocks leave
    (by rw [leaveState]; simpa using wrote 0 (by decide))
    (by rw [leaveState]; exact wrote 1 (by decide))
    (by rw [leaveState]; exact wrote 2 (by decide))
  have preStore : out.mem = writeWords mid.mem p (accDigit mid) 3 := by
    rw [written, leaveState, stopped]
    simp only [writeWords, accDigit, Nat.reduceMul, if_pos rfl, if_neg (by decide : ¬1 = 0),
      if_neg (by decide : ¬2 = 0), if_neg (by decide : ¬2 = 1), BitVec.add_zero]
    rfl
  have word (i : Nat) (hi : i < 3) : out.mem.read64 (p + BitVec.ofNat 64 (8 * i)) = accDigit mid i := by
    rw [preStore]
    exact writeWords_word _ _ _ 3 i hi (by decide)
  have acc : stateAccumulator out.mem p = blockAccumulator mid := by
    unfold stateAccumulator blockAccumulator
    have wa : out.mem.read64 p = mid.readReg64 .x4 := by simpa [accDigit] using word 0 (by decide)
    have wb : out.mem.read64 (p + 8#64) = mid.readReg64 .x5 := by simpa [accDigit] using word 1 (by decide)
    have wc : out.mem.read64 (p + 16#64) = mid.readReg64 .x6 := by simpa [accDigit] using word 2 (by decide)
    rw [wa, wb, wc]
  have exactResult : stateAccumulator out.mem p =
      nativeAbsorb (limb s 3).toNat (limb s 4).toNat
        (stateAccumulator s.mem p) (messageChunks (messageAt s.mem (s.readReg64 .x1) (blocksInputCount s))) pad := by
    rw [acc, result.acc, r0, r1, startAcc, memory, source, startCount]
  have outRunning : out.status = .Running := finalStatus.trans leaveLive
  obtain ⟨last, done⟩ := fragment_replay finish_checked leavePC leaveCode outRunning
  have serial : Replay (blocksImage base) s (blocksPath (blocksInputCount s))
      (first ++ (loopTrace ++ (branchTrace ++ last))) out := by
    simpa only [blocksPath, leaveBlocks, List.append_assoc] using prologue.append (loop.append (branch.append done))
  refine ⟨out, _, serial,
    ⟨exactResult, ?_, by rw [acc]; exact result.reduced, ?_, status, ?_, outRunning, ?_⟩⟩
  · rw [exactResult, nativeBlocks_refines _ _ _ _ _ entry.keyAligned]
    rfl
  · rw [finalPC, stopped]
    exact result.link.trans link
  · rw [finalSP, stopped]
    change mid.sp + 16#64 = _
    rw [result.sp, stack, BitVec.sub_add_cancel]
  · intro a scratch output
    rw [preStore, writeWords_outside _ _ _ 3 _ output, result.frame a (by rwa [stack]), memory]

end Crypto.Poly1305.ARM64
