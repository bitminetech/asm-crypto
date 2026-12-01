import Proofs.Poly1305.ARM64BlockCycle

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported

def blockLoop (count : Nat) : List Arm64.Instr :=
  if count = 0 then [] else blockCycle count ++ blockLoop (count - 16)
termination_by count
decreasing_by omega

private theorem consumed_tail {s t : Arm64.State} {pad : Bool}
    (result : CycleResult s t pad) (grants : CycleGrants s) :
    messageAt t.mem (t.readReg64 .x1) (remaining t) =
      messageAt s.mem (s.readReg64 .x1 + 16#64) (remaining s - 16) := by
  rw [result.count, result.source]
  split
  · apply messageAt_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read8_of_cell _ (result.frame _ (grants.separate (16 + i) (by omega)))
  · rename_i short
    have empty : remaining s - 16 = 0 := by omega
    rw [empty]
    rfl

structure LoopResult (before out : Arm64.State) (pad : Bool) : Prop where
  count : remaining out = 0
  sp : out.sp = before.sp
  state : out.readReg64 .x0 = before.readReg64 .x0
  link : out.readReg64 .lr = before.readReg64 .lr
  acc : blockAccumulator out =
    nativeAbsorb (before.readReg64 .x7).toNat (before.readReg64 .x8).toNat
      (blockAccumulator before) (messageChunks (messageAt before.mem (before.readReg64 .x1) (remaining before))) pad
  reduced : blockAccumulator out < 4 * radix ^ 2 + radix
  frame : ∀ p, 16 ≤ (p - before.sp).toNat → out.mem.cells p = before.mem.cells p
  canWrite : ∀ p w, out.mem.canWrite p w = before.mem.canWrite p w

set_option maxHeartbeats 5500000 in
theorem run_block_loop {base : Word} (count : Nat) (s : Arm64.State) (pad : Bool) (length : remaining s = count)
    (pc : s.pc = base + 24#64) (code : (blocksImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : 0 < count → CycleGrants s) (keys : BlockRegisters s pad) :
    ∃ out events, Replay (blocksImage base) s (blockLoop count) events out ∧ out.pc = base + 24#64 ∧
      (blocksImage base).CodeLoaded out.mem ∧ LoopResult s out pad := by
  induction count using Nat.strong_induction_on generalizing s with
  | h count ih =>
    by_cases zero : count = 0
    · rw [blockLoop, if_pos zero]
      have done : remaining s = 0 := length.trans zero
      refine ⟨s, [], .nil s live, pc, code, ⟨done, rfl, rfl, rfl, ?_, keys.reduced, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      simp [done, messageChunks, nativeAbsorb]
    · have active : 0 < count := Nat.pos_of_ne_zero zero
      have held := grants active
      obtain ⟨mid, earlier, first, midCode, midPc, cycle⟩ := run_block_cycle s pad pc code live held keys (by rwa [length])
      have rest : remaining mid = count - 16 := cycle.count.trans (congrArg (· - 16) length)
      have smaller : count - 16 < count := by omega
      obtain ⟨out, later, last, outPC, outCode, loop⟩ := ih (count - 16) smaller mid rest midPc midCode
        first.done_running
        (fun hasInput => cycle_result_grants cycle held (by rwa [rest])) cycle.registers
      rw [blockLoop, if_neg zero]
      refine ⟨out, earlier ++ later, ?_, outPC, outCode,
        ⟨loop.count, loop.sp.trans cycle.sp, loop.state.trans cycle.state, loop.link.trans cycle.link, ?_, loop.reduced,
          ?_, fun p w => (loop.canWrite p w).trans (cycle.canWrite p w)⟩⟩
      · have first' : Replay (blocksImage base) s (blockCycle count) earlier mid := by rwa [length] at first
        exact first'.append last
      · rw [loop.acc, cycle.lowKey, cycle.highKey, cycle.acc, consumed_tail cycle held,
          messageChunks_head s.mem (s.readReg64 .x1) (remaining s) (by rwa [length])]
        rfl
      · intro p outside
        exact (loop.frame p (by rwa [cycle.sp])).trans (cycle.frame _ outside)

private theorem copy_length (n : Nat) : (tailCopyCode n).length = 5 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tailCopyCode, List.length_append, ih, show copyTailByte.length = 5 by decide +kernel, Nat.mul_succ]

private theorem cycle_length (n : Nat) : (blockCycle n).length =
    36 + if n < 16 then 4 + 5 * n else 0 := by
  unfold blockCycle cycleSetup
  simp only [List.length_append, show blocksGuard.length = 3 by decide, show blockInput.length = 4 by decide,
    show blockAdd.length = 3 by decide, show blockMultiply.length = 19 by decide, show blockFold.length = 6 by decide,
    List.length_singleton]
  split
  · simp only [prepareTailCode, List.length_append, copy_length, show clearTail.length = 2 by decide,
      show selectTail.length = 2 by decide]
    omega
  · rfl

theorem block_loop_bound (n : Nat) : (blockLoop n).length ≤ 90 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · simp [blockLoop, zero]
    · rw [blockLoop, if_neg zero, List.length_append, cycle_length]
      have shorter := ih (n - 16) (by omega)
      split <;> omega

theorem block_loop_allowed (n : Nat) : (blockLoop n).all localInstruction = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [blockLoop]
    split
    · rfl
    · simp [block_cycle_allowed, ih (n - 16) (by omega)]

end Crypto.Poly1305.ARM64
