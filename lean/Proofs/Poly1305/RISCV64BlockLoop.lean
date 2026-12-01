import Proofs.Poly1305.RISCV64BlockCycle

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (read8_of_cell)

def blockLoop (count : Nat) : List Op :=
  if count = 0 then [] else blockCycle count ++ blockLoop (count - 16)
termination_by count
decreasing_by omega

private theorem advanced_message {s t : CPU} {pad : Bool} (step : CycleResult s t pad)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    messageAt t.mem (t.reg 11#5) (remaining t) = messageAt s.mem (s.reg 11#5 + 16#64) (remaining s - 16) := by
  rw [step.count, step.source]
  split
  · apply messageAt_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read8_of_cell _ (step.frame _ (apart (16 + i) (by omega)))
  · rename_i short
    have empty : remaining s - 16 = 0 := by omega
    rw [empty]
    rfl

private theorem advanced_separation {s t : CPU} {pad : Bool} (step : CycleResult s t pad)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    ∀ i < remaining t, 16 ≤ (t.reg 11#5 + BitVec.ofNat 64 i - t.reg 2#5).toNat := by
  intro i hi
  have before := step.count
  rw [before] at hi
  have full : 16 ≤ remaining s := by omega
  rw [step.source, if_pos full, step.sp, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact apart (16 + i) (by omega)

structure LoopResult (before out : CPU) (pad : Bool) : Prop where
  pc : out.pc = before.pc
  count : remaining out = 0
  sp : out.reg 2#5 = before.reg 2#5
  state : out.reg 10#5 = before.reg 10#5
  link : out.reg 1#5 = before.reg 1#5
  acc : blockAccumulator out =
    nativeAbsorb (before.reg 16#5).toNat (before.reg 17#5).toNat
      (blockAccumulator before) (messageChunks (messageAt before.mem (before.reg 11#5) (remaining before))) pad
  reduced : blockAccumulator out < 4 * radix ^ 2 + radix
  frame : ∀ p, 16 ≤ (p - before.reg 2#5).toNat → out.mem.cells p = before.mem.cells p

attribute [local irreducible] blockCycle

set_option maxHeartbeats 6400000 in
theorem block_loop (s : CPU) (n : Nat) (pad : Bool) (length : remaining s = n) (keys : BlockRegisters s pad)
    (apart : ∀ i < n, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    LoopResult s (execute (blockLoop n) s) pad := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases zero : n = 0
    · rw [blockLoop, if_pos zero]
      have done := length.trans zero
      refine ⟨rfl, done, rfl, rfl, rfl, ?_, keys.reduced, fun _ _ => rfl⟩
      simp [done, messageChunks, nativeAbsorb, execute]
    · have live : 0 < remaining s := by rw [length]; exact Nat.pos_of_ne_zero zero
      have separation : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat := by
        rw [length]
        exact apart
      let mid := execute (blockCycle (remaining s)) s
      have first : CycleResult s mid pad := run_block_cycle s pad keys live separation
      have after : remaining mid = n - 16 := first.count.trans (congrArg (· - 16) length)
      have rest := ih (n - 16) (by omega) mid after first.registers
        (fun i hi => advanced_separation first separation i (by rwa [after]))
      rw [blockLoop, if_neg zero, execute_append]
      have midEq : execute (blockCycle n) s = mid := by simp only [mid, length]
      rw [midEq]
      refine ⟨rest.pc.trans first.pc, rest.count, rest.sp.trans first.sp, rest.state.trans first.state,
        rest.link.trans first.link, ?_, rest.reduced, ?_⟩
      · rw [rest.acc, first.lowKey, first.highKey, first.acc, advanced_message first separation,
          messageChunks_head s.mem (s.reg 11#5) (remaining s) (by rwa [length])]
        rfl
      · intro p away
        exact (rest.frame p (by rwa [first.sp])).trans (first.frame p away)

end Crypto.Poly1305.RISCV64
