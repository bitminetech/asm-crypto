import Proofs.BlsFp12CyclotomicPow.BitScan
import Proofs.KzgBitReversal.X86ScanBit

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86

private theorem prefix_clz (word : BitVec 64) (nonzero : word ≠ 0#64) (width : Nat)
    (inside : topBit word < width) (fits : width ≤ 64) :
    Value.clzN word width = width - 1 - topBit word := by
  induction width with
  | zero => omega
  | succ n ih =>
    rw [Value.clzN]
    by_cases highest : n = topBit word
    · rw [highest]
      simp [top_set word nonzero]
    · have below : topBit word < n := by omega
      have above : word.getLsbD n = false := by
        have upper := (top_bounds word nonzero).2
        have smaller := Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide : 0 < 2) below)
        exact Nat.testBit_lt_two_pow smaller
      have count : 1 + (n - 1 - topBit word) = n + 1 - 1 - topBit word := by omega
      simp [above, ih below (by omega), count]

theorem scan_top (word : BitVec 64) (nonzero : word ≠ 0#64) :
    Value.bitScanReverse .q word = topBit word := by
  unfold Value.bitScanReverse Value.clz
  rw [Value.trunc_q]
  change 63 - Value.clzN word 64 = topBit word
  have fits := top_in_word word nonzero
  rw [prefix_clz word nonzero 64 fits (Nat.le_refl _)]
  omega

def scanTop : Instr := ⟨.bitcnt .bsr .q .r13 (.reg .r12), 4⟩

set_option maxHeartbeats 2000000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) (nonzero : s.regs.get .r12 ≠ 0#64) :
    let out := step scanTop s
    out.regs = s.regs.set .r13 (BitVec.ofNat 64 (topBit (s.regs.get .r12))) ∧
    out.rip = s.rip + 4#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [scanTop, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.getReg, Value.trunc_q, bitScanStep, Cpu.undefBit, Cpu.setFlags,
    Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.isZero, nonzero, scan_top _ nonzero]

end Crypto.BlsFp12CyclotomicPow.X86_64
