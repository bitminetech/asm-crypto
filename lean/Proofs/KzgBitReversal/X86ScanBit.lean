import Proofs.KzgBitReversal.X86Code
import Proofs.KzgBitReversal.IndexWords

namespace Crypto.KzgBitReversal.X86_64

open X86

private theorem power_prefix_clz (bits n : Nat) (inside : bits < n) (fits : n ≤ 64) :
    Value.clzN (BitVec.ofNat 64 (2 ^ bits)) n = n - 1 - bits := by
  induction n with
  | zero => omega
  | succ n ih =>
    have nFit : n < 64 := by omega
    rw [Value.clzN]
    simp only [BitVec.getLsbD_ofNat, nFit, Nat.testBit_two_pow, decide_true, Bool.true_and]
    by_cases highest : n = bits
    · simp [highest]
    · have below : bits < n := by omega
      have count : 1 + (n - 1 - bits) = n + 1 - 1 - bits := by omega
      simp [Ne.symm highest, ih below (by omega), count]

theorem power_bsr (bits : Nat) (fits : bits < 64) :
    Value.bitScanReverse .q (BitVec.ofNat 64 (2 ^ bits)) = bits := by
  unfold Value.bitScanReverse Value.clz
  rw [Value.trunc_q]
  change 63 - Value.clzN (BitVec.ofNat 64 (2 ^ bits)) 64 = bits
  rw [power_prefix_clz bits 64 fits (Nat.le_refl _)]
  omega

def bsr : Instr := ⟨.bitcnt .bsr .q .r13 (.reg .rbp), 4⟩

set_option maxHeartbeats 2000000 in
theorem bsr_effect (s : Cpu) (bits : Nat) (fits : bits < 64) (live : s.ms = none)
    (value : s.regs.get .rbp = BitVec.ofNat 64 (2 ^ bits)) :
    let out := step bsr s
    out.regs = s.regs.set .r13 (BitVec.ofNat 64 bits) ∧ out.rip = s.rip + 4#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  have bound : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) fits
  have nonzero : BitVec.ofNat 64 (2 ^ bits) ≠ 0#64 := by
    intro h
    have zero := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_zero] at zero
    exact (Nat.ne_of_gt (by positivity : 0 < 2 ^ bits)) zero
  simp (config := {decide := true}) [bsr, step, bitcntEncodable, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Value.trunc_q, bitScanStep,
    Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.isZero, value,
    nonzero, power_bsr bits fits]

end Crypto.KzgBitReversal.X86_64
