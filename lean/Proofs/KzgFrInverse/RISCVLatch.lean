import Proofs.KzgFrInverse.RISCVCode
import Proofs.RISCV64.RegisterFrame

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def decrement : Op := scalar (.addi 19#5 19#5 (-1#64)) 2

def continueLoop (d : Addr) : Op := .core (.branchNonnegative 19#5 d)

theorem latch_decodes :
    powerAt 0x78 = some decrement ∧ powerAt 0x7a = some (continueLoop (-26#64)) ∧
    powerAt 0xac = some decrement ∧ powerAt 0xae = some (continueLoop (-46#64)) := by
  decide +kernel

theorem decrement_effect (s : CPU) :
    decrement.step s = (s.advance 2).put 19#5 (s.reg 19#5 - 1#64) := by
  rw [BitVec.sub_eq_add_neg]
  rfl

set_option maxRecDepth 8192 in
private theorem counter_nonnegative (i : Fin 256) :
    decide (0 ≤ (BitVec.ofNat 64 i.val - 1#64).toInt) = decide (0 < i.val) := by
  have h : ∀ j : Fin 256,
      decide (0 ≤ (BitVec.ofNat 64 j.val - 1#64).toInt) = decide (0 < j.val) := by decide +kernel
  exact h i

set_option maxRecDepth 8192 in
theorem latch_effect (s : CPU) (i : Fin 256) (d : Addr)
    (counter : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let out := (continueLoop d).step (decrement.step s)
    out.pc = (if 0 < i.val then s.pc + (2#64 + d) else s.pc + 6#64) ∧
      out.reg 19#5 = s.reg 19#5 - 1#64 ∧ out.mem = s.mem := by
  let next := decrement.step s
  have nextReg : next.reg 19#5 = s.reg 19#5 - 1#64 := by
    change (decrement.step s).reg 19#5 = _
    rw [decrement_effect]
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have nextPC : next.pc = s.pc + 2#64 := by
    change (decrement.step s).pc = _
    rw [decrement_effect]
    rfl
  have nextMem : next.mem = s.mem := by
    change (decrement.step s).mem = _
    rw [decrement_effect]
    rfl
  have guard : (0 ≤ (next.reg 19#5).toInt) ↔ 0 < i.val := by
    rw [nextReg, counter]
    exact decide_eq_decide.mp (counter_nonnegative i)
  change ((continueLoop d).step next).pc = _ ∧ ((continueLoop d).step next).reg 19#5 = _ ∧
    ((continueLoop d).step next).mem = _
  change (if 0 ≤ (next.reg 19#5).toInt then {next with pc := next.pc + d} else next.advance 4).pc = _ ∧
    (if 0 ≤ (next.reg 19#5).toInt then {next with pc := next.pc + d} else next.advance 4).reg 19#5 = _ ∧
    (if 0 ≤ (next.reg 19#5).toInt then {next with pc := next.pc + d} else next.advance 4).mem = _
  simp only [guard]
  by_cases more : 0 < i.val
  · simp only [if_pos more]
    refine ⟨?_, ?_, nextMem⟩
    · change next.pc + d = s.pc + (2#64 + d)
      rw [nextPC, BitVec.add_assoc]
    · simpa only [Crypto.RISCV64.CPU.reg] using nextReg
  · simp only [if_neg more]
    refine ⟨?_, ?_, ?_⟩
    · change next.pc + 4#64 = _
      rw [nextPC, BitVec.add_assoc]
      rfl
    · simpa only [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg] using nextReg
    · simpa only [Crypto.RISCV64.CPU.advance] using nextMem

end Crypto.Kzg.FrInverse.RISCV64
