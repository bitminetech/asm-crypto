import Proofs.Poly1305.RISCV64BlockLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)

structure BlocksEntry (s : CPU) (pad : Bool) : Prop where
  apart : ∀ i < 6, ∀ a b : Fin 8,
    s.reg 10#5 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val ≠
      stackFloor s + 16#64 + BitVec.ofNat 64 b.val
  sourceScratch : ∀ i < blocksInputCount s, 24 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - stackFloor s).toNat
  padBit : blocksPadWord s = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator s.mem (s.reg 10#5) < 4 * radix ^ 2 + radix
  lowKey : (limb s 3).toNat < 2 ^ 60
  highKey : (limb s 4).toNat < 2 ^ 60
  keyAligned : (limb s 4).toNat % 4 = 0
  scale : (limb s 5).toNat = (limb s 4).toNat + (limb s 4).toNat / 4

def blocksLeave : List Op := blocksGuard.take 1 ++ blocksFinish
def blocksPath (n : Nat) : List Op := blocksEnter ++ blockLoop n ++ blocksLeave

def accDigit (s : CPU) (i : Nat) : Word :=
  if i = 0 then s.reg 13#5 else if i = 1 then s.reg 14#5 else s.reg 15#5

structure BlocksSerial (before after : CPU) (pad : Bool) : Prop where
  exactAccumulator : stateAccumulator after.mem (before.reg 10#5) =
    nativeAbsorb (limb before 3).toNat (limb before 4).toNat
      (stateAccumulator before.mem (before.reg 10#5))
      (messageChunks (messageAt before.mem (before.reg 11#5) (blocksInputCount before))) pad
  reference : stateAccumulator after.mem (before.reg 10#5) % modulus =
    absorb (packWords (limb before 3) (limb before 4)) (stateAccumulator before.mem (before.reg 10#5))
      (paddedBlocks (messageAt before.mem (before.reg 11#5) (blocksInputCount before)) pad) % modulus
  reduced : stateAccumulator after.mem (before.reg 10#5) < 4 * radix ^ 2 + radix
  returns : after.pc = before.reg 1#5 &&& ~~~(1#64)
  status : after.reg 10#5 = 0#64
  stack : after.reg 2#5 = before.reg 2#5
  frame : ∀ p, 24 ≤ (p - stackFloor before).toNat → 24 ≤ (p - before.reg 10#5).toNat →
    after.mem.cells p = before.mem.cells p

attribute [local irreducible] blocksEnter blocksFinish

private theorem slot_outside (m : Arm64.Memory) (floor p value : Word) (scratch : 24 ≤ (p - floor).toNat) :
    (m.write64 (floor + 16#64) value).cells p = m.cells p := by
  have away := Crypto.Keccak256.outside_word_of_distance (base := floor) (p := p)
    (word := 2) (by decide) scratch
  simpa [writeWords, Crypto.Keccak256.wordAddress] using
    (writeWords_outside m (floor + 16#64) (fun _ => value) 1 p away)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem run_blocks (s : CPU) (pad : Bool) (entry : BlocksEntry s pad) :
    BlocksSerial s (execute (blocksPath (blocksInputCount s)) s) pad := by
  let start := execute blocksEnter s
  obtain ⟨a0, a1, a2, r0, r1, r5, state, source, count, stack, link, _, memory⟩ := enter_blocks s entry.apart
  have startCount : remaining start = blocksInputCount s := congrArg BitVec.toNat count
  have startAcc : blockAccumulator start = stateAccumulator s.mem (s.reg 10#5) := by
    unfold blockAccumulator stateAccumulator
    rw [a0, a1, a2]
    simp [limb]
  have refs : BlockRegisters start pad := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [r0]; exact entry.lowKey
    · rw [r1]; exact entry.highKey
    · rw [r5, r1]; exact entry.scale
    · rw [memory, stack, Crypto.Keccak256.readWord_write_same, entry.padBit]
    · rw [startAcc]; exact entry.reduced
  have sourcePreserved : messageAt start.mem (start.reg 11#5) (remaining start) =
      messageAt s.mem (s.reg 11#5) (blocksInputCount s) := by
    rw [source, startCount, memory]
    apply messageAt_congr
    intro i hi
    exact read8_of_cell _ (slot_outside _ _ _ _ (entry.sourceScratch i hi))
  let mid := execute (blockLoop (blocksInputCount s)) start
  have result : LoopResult start mid pad := block_loop start _ pad startCount refs (by
    intro i hi
    rw [source, stack]
    exact Nat.le_trans (by decide) (entry.sourceScratch i hi))
  let leave := execute (blocksGuard.take 1) mid
  have stopped : leave = {mid with pc := mid.pc + 190#64} := by
    have empty : mid.reg 12#5 = 0#64 := BitVec.eq_of_toNat_eq result.count
    change execute (blocksGuard.take 1) mid = _
    rw [zero_guard, if_pos empty]
  let out := execute blocksFinish leave
  obtain ⟨written, finalSP, finalPC, status⟩ := finish_blocks leave
  let p := s.reg 10#5
  have leaveState : leave.reg 10#5 = p := by
    rw [stopped]
    exact result.state.trans state
  have preStore : out.mem = writeWords mid.mem p (accDigit mid) 3 := by
    rw [written, leaveState, stopped]
    simp [writeWords, accDigit, CPU.reg]
  have word (i : Nat) (hi : i < 3) : out.mem.read64 (p + BitVec.ofNat 64 (8 * i)) = accDigit mid i := by
    rw [preStore]
    exact writeWords_word _ _ _ 3 i hi (by decide)
  have acc : stateAccumulator out.mem p = blockAccumulator mid := by
    unfold stateAccumulator blockAccumulator
    have wa : out.mem.read64 p = mid.reg 13#5 := by simpa [accDigit] using word 0 (by decide)
    have wb : out.mem.read64 (p + 8#64) = mid.reg 14#5 := by simpa [accDigit] using word 1 (by decide)
    have wc : out.mem.read64 (p + 16#64) = mid.reg 15#5 := by simpa [accDigit] using word 2 (by decide)
    rw [wa, wb, wc]
  have exactResult : stateAccumulator out.mem p =
      nativeAbsorb (limb s 3).toNat (limb s 4).toNat
        (stateAccumulator s.mem p) (messageChunks (messageAt s.mem (s.reg 11#5) (blocksInputCount s))) pad := by
    rw [acc, result.acc, r0, r1, startAcc, sourcePreserved]
  have whole : execute (blocksPath (blocksInputCount s)) s = out := by
    unfold blocksPath blocksLeave
    rw [execute_append, execute_append, execute_append]
  rw [whole]
  refine ⟨exactResult, ?_, by rw [acc]; exact result.reduced, ?_, status, ?_, ?_⟩
  · rw [exactResult, nativeBlocks_refines _ _ _ _ _ entry.keyAligned]
    rfl
  · rw [finalPC, stopped]
    change mid.reg 1#5 &&& ~~~(1#64) = _
    rw [result.link, link]
  · rw [finalSP, stopped]
    change mid.reg 2#5 + 32#64 = _
    rw [result.sp, stack, stackFloor, BitVec.sub_add_cancel]
  · intro a scratch output
    rw [preStore, writeWords_outside _ _ _ 3 _ output, result.frame a (by
      rw [stack]
      exact Nat.le_trans (by decide) scratch), memory]
    exact slot_outside _ _ _ _ scratch

end Crypto.Poly1305.RISCV64
