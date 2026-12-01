import Proofs.Poly1305.X86BlockCycle

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

def blockLoop (n : Nat) : List Instr :=
  if n = 0 then [] else blockCycle n ++ blockLoop (n - 16)
termination_by n
decreasing_by omega

private theorem next_message {s t : Cpu} {pad : Bool} (step : CycleResult s t pad)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    messageAt (byteView t.mem) (t.regs.get .rsi) (remaining t) =
      messageAt (byteView s.mem) (s.regs.get .rsi + 16#64) (remaining s - 16) := by
  rw [step.count, step.source]
  split
  · apply messageAt_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact step.frame _ (apart (16 + i) (by omega))
  · rename_i short
    have done : remaining s - 16 = 0 := by omega
    rw [done]
    rfl

private theorem next_separation {s t : Cpu} {pad : Bool} (step : CycleResult s t pad)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    ∀ i < remaining t, 16 ≤ (t.regs.get .rsi + BitVec.ofNat 64 i - t.regs.get .rsp).toNat := by
  intro i hi
  rw [step.count] at hi
  have full : 16 ≤ remaining s := by omega
  rw [step.source, if_pos full, step.sp, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact apart (16 + i) (by omega)

structure LoopResult (before out : Cpu) (pad : Bool) : Prop where
  pc : out.rip = before.rip
  live : out.ms = none
  count : remaining out = 0
  sp : out.regs.get .rsp = before.regs.get .rsp
  state : out.regs.get .rdi = before.regs.get .rdi
  acc : blockAccumulator out = nativeAbsorb (before.regs.get .r11).toNat (before.regs.get .rbx).toNat
    (blockAccumulator before) (messageChunks (messageAt (byteView before.mem) (before.regs.get .rsi) (remaining before))) pad
  reduced : blockAccumulator out < 4 * radix ^ 2 + radix
  frame : ∀ p, 16 ≤ (p - before.regs.get .rsp).toNat → out.mem.read p = before.mem.read p

attribute [local irreducible] blockCycle

set_option maxHeartbeats 6800000 in
theorem block_loop (s : Cpu) (n : Nat) (pad : Bool) (count : remaining s = n) (keys : BlockRegisters s pad)
    (live : s.ms = none) (targets : CycleTargets s)
    (apart : ∀ i < n, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    LoopResult s (execute (blockLoop n) s) pad := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      have done := count.trans empty
      refine ⟨rfl, live, done, rfl, rfl, ?_, keys.reduced, fun _ _ => rfl⟩
      simp [done, messageChunks, nativeAbsorb, execute]
    · have active : 0 < remaining s := by rw [count]; exact Nat.pos_of_ne_zero empty
      have separated : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat := by
        rw [count]
        exact apart
      let mid := execute (blockCycle (remaining s)) s
      have first : CycleResult s mid pad := run_block_cycle s pad keys live targets active separated
      have restCount : remaining mid = n - 16 := first.count.trans (congrArg (· - 16) count)
      have restTargets : CycleTargets mid := ⟨by rw [first.pc]; exact targets.test, by rw [first.pc]; exact targets.done,
        by rw [first.pc]; exact targets.full, by rw [first.pc]; exact targets.copy⟩
      have rest := ih (n - 16) (by omega) mid restCount first.registers first.live restTargets
        (fun i hi => next_separation first separated i (by rwa [restCount]))
      rw [blockLoop, if_neg empty, execute_append]
      have actual : execute (blockCycle n) s = mid := by simp only [mid, count]
      rw [actual]
      refine ⟨rest.pc.trans first.pc, rest.live, rest.count, rest.sp.trans first.sp, rest.state.trans first.state,
        ?_, rest.reduced, ?_⟩
      · rw [rest.acc, first.lowKey, first.highKey, first.acc, next_message first separated,
          messageChunks_head (byteView s.mem) (s.regs.get .rsi) (remaining s) (by rwa [count])]
        rfl
      · intro p outside
        exact (rest.frame p (by rwa [first.sp])).trans (first.frame p outside)

end Crypto.Poly1305.X86_64
