import Proofs.KzgBitReversal.RISCV64Reverse

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)

@[local simp] private theorem zero_register (s : CPU) : s.reg 0#5 = 0#64 :=
  Crypto.RISCV64.reg_zero s

private theorem shift_power (n : Nat) (fit : n + 1 < 64) :
    BitVec.ofNat 64 (2 ^ (n + 1)) >>> (1 : Nat) = BitVec.ofNat 64 (2 ^ n) := by
  have fits : 2 ^ (n + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) fit
  rw [shift_one _ fits, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

abbrev runLog := repeatReverse (execute logStep) (execute logFinish)

structure LogResult (s out : CPU) (n : Nat) : Prop where
  value : out.reg 5#5 = s.reg 5#5 + BitVec.ofNat 64 n
  pc : out.pc = s.pc + 12#64
  memory : out.mem = s.mem

attribute [local irreducible] execute repeatReverse

theorem log_loop (n : Nat) (s : CPU) (fits : n < 64)
    (pending : s.reg 6#5 = BitVec.ofNat 64 (2 ^ n)) :
    LogResult s (runLog n s) n := by
  induction n generalizing s with
  | zero =>
    rw [runLog, repeatReverse.eq_1]
    have done : s.reg 6#5 >>> (1 : Nat) = 0#64 := by rw [pending]; rfl
    obtain ⟨pc, _, value, memory⟩ := log_finish s done
    exact ⟨by simpa [BitVec.add_zero] using value, pc, memory⟩
  | succ n ih =>
    rw [runLog, repeatReverse.eq_2]
    have shifted : s.reg 6#5 >>> (1 : Nat) = BitVec.ofNat 64 (2 ^ n) :=
      by rw [pending, shift_power n fits]
    have nonzero : s.reg 6#5 >>> (1 : Nat) ≠ 0#64 := by
      rw [shifted]
      intro h
      have power : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have impossible := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt power, BitVec.toNat_zero] at impossible
      exact (Nat.ne_of_gt (by positivity : 0 < 2 ^ n)) impossible
    obtain ⟨pc, nextPending, nextCount, memory⟩ := log_continue s nonzero
    have tail := ih (execute logStep s) (by omega) (nextPending.trans shifted)
    refine ⟨?_, tail.pc.trans (congrArg (· + 12#64) pc), tail.memory.trans memory⟩
    rw [tail.value, nextCount, BitVec.ofNat_add, BitVec.add_assoc]
    exact congrArg (_ + ·) (BitVec.add_comm _ _)

theorem setup_log (s : CPU) :
    let out := execute setupLog s
    out.pc = s.pc + 4 ∧ out.reg 5#5 = 0#64 ∧ out.reg 6#5 = s.reg 11#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [setupLog, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

theorem setup_index (s : CPU) :
    let out := execute setupIndex s
    out.pc = s.pc + 4 ∧ out.reg 13#5 = s.reg 5#5 ∧ out.reg 14#5 = 0#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [setupIndex, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

theorem setup_reverse (s : CPU) :
    let out := execute setupReverse s
    out.pc = s.pc + 6 ∧ out.reg 15#5 = s.reg 14#5 ∧ out.reg 16#5 = s.reg 13#5 ∧
      out.reg 17#5 = 0#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [setupReverse, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

theorem paired_effect (s : CPU) :
    let out := paired.step s
    out.pc = (if (s.reg 14#5).toNat < (s.reg 17#5).toNat then s.pc + 4 else s.pc + 44) ∧
      out.regs = s.regs ∧ out.mem = s.mem := by
  by_cases h : (s.reg 14#5).toNat < (s.reg 17#5).toNat <;>
    simp [paired, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, BitVec.ult, h]

end Crypto.KzgBitReversal.RISCV64
