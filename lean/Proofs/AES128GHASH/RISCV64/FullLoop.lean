import Proofs.AES128GHASH.RISCV64.BlockFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg)

def guarded (s : CPU) : CPU := runDecoded fullGate (runDecoded emptyGate s)

theorem full_guard_effect (s : CPU) (full : 16 ≤ (count s).toNat) :
    let out := guarded s
    out.pc = s.pc + 42#64 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ≠ 5#5 → out.reg r = s.reg r := by
  have nonzero : count s ≠ 0#64 := by
    intro eq
    rw [eq] at full
    simp at full
  unfold guarded
  rw [empty_gate_effect, if_neg nonzero]
  let tested := ({s with pc := s.pc + 4#64} : CPU)
  have sameCount : count tested = count s := rfl
  rw [full_gate_effect]
  change ({tested.put 5#5 16#64 with pc := if 16 ≤ (count tested).toNat then tested.pc + 38#64 else tested.pc + 6#64} : CPU).pc = _ ∧ _
  rw [sameCount, if_pos full]
  refine ⟨?_, rfl, ?_⟩
  · change s.pc + 4#64 + 38#64 = s.pc + 42#64
    rw [BitVec.add_assoc]
    rfl
  · intro r kept
    change (tested.put 5#5 16#64).reg r = s.reg r
    have restored : tested.reg r = s.reg r := rfl
    by_cases zero : r = (0 : Reg)
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [Crypto.RISCV64.reg_put, if_neg zero, if_neg kept, restored]

def runFullCycle (s : CPU) : CPU := runBlock (guarded s)

attribute [local irreducible] runBlock guarded

theorem full_cycle_effect (s : CPU) (full : 16 ≤ (count s).toNat) (reduction : hasReduction s) :
    let out := runFullCycle s
    (limbsState out).input.pack = mul ((limbsState s).input.pack ^^^ (packedInput s).pack)
      ((Limbs.mk (s.reg 16#5) (s.reg 17#5)).pack) ∧
    out.mem = s.mem ∧ out.pc = s.pc ∧ hasReduction out ∧
    out.reg 12#5 = s.reg 12#5 + 16#64 ∧ count out = count s - 16#64 ∧
    ∀ r : Reg, r ∈ headerRegs → out.reg r = s.reg r := by
  let ready := guarded s
  obtain ⟨pc, mem, regs⟩ := full_guard_effect s full
  have constant : hasReduction ready := (regs 9#5 (by decide)).trans reduction
  have data : packedInput ready = packedInput s := by
    unfold packedInput
    rw [mem, regs 12#5 (by decide)]
  have rolling : (limbsState ready).input = (limbsState s).input := by
    change Limbs.mk (ready.reg 14#5) (ready.reg 15#5) = _
    rw [regs 14#5 (by decide), regs 15#5 (by decide)]
    rfl
  obtain ⟨value, memory, resultPC⟩ := run_block_effect ready constant
  obtain ⟨cursor, remaining⟩ := block_cursor ready
  have kept (r : Reg) (member : r ∈ headerRegs) : (runBlock ready).reg r = s.reg r := by
    have not5 : r ≠ 5#5 := by
      intro eq
      subst r
      exact (show ¬ (5#5 : Reg) ∈ headerRegs by decide) member
    exact (block_preserves ready r member).trans (regs r not5)
  have left : count (runBlock ready) = count ready - 16#64 := remaining
  refine ⟨?_, memory.trans mem, ?_,
    (kept 9#5 (by decide)).trans reduction, cursor.trans (congrArg (· + 16#64) (regs 12#5 (by decide))),
    left.trans (congrArg (· - 16#64) (regs 13#5 (by decide))), kept⟩
  · change (limbsState (runBlock ready)).input.pack = _
    have keyHigh : ready.reg 16#5 = s.reg 16#5 := regs 16#5 (by decide)
    have keyLow : ready.reg 17#5 = s.reg 17#5 := regs 17#5 (by decide)
    rw [value, rolling, data, keyHigh, keyLow]
  · change (runBlock ready).pc = _
    rw [resultPC, pc, BitVec.add_sub_cancel]

#print axioms full_cycle_effect
end AES128GHASH.RV64
