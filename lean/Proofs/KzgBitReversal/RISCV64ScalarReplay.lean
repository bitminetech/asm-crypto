import Proofs.KzgBitReversal.RISCV64ExchangeReplay

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants DataGrants checkFragment fragment_replay)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def logContinue : List Op := logStep.drop 2
def reverseBody : List Op := reverseStep.drop 1

theorem log_guard_checked : checkFragment riscvInstructions 6 logFinish = true := by decide +kernel
theorem log_body_checked : checkFragment riscvInstructions 14 logContinue = true := by decide +kernel
theorem reverse_guard_checked : checkFragment riscvInstructions 28 reverseFinish = true := by decide +kernel
theorem reverse_body_checked : checkFragment riscvInstructions 32 reverseBody = true := by decide +kernel
theorem zero_checked : checkFragment riscvInstructions 0 [zeroSize] = true := by decide +kernel
theorem setup_log_checked : checkFragment riscvInstructions 2 setupLog = true := by decide +kernel
theorem setup_index_checked : checkFragment riscvInstructions 18 setupIndex = true := by decide +kernel
theorem setup_reverse_checked : checkFragment riscvInstructions 22 setupReverse = true := by decide +kernel
theorem paired_checked : checkFragment riscvInstructions 48 [paired] = true := by decide +kernel
theorem addresses_checked : checkFragment riscvInstructions 52 addresses = true := by decide +kernel
theorem advance_checked : checkFragment riscvInstructions 92 advance = true := by decide +kernel
theorem return_checked : checkFragment riscvInstructions 98 [returnOp] = true := by decide +kernel

theorem log_finishes_without_data (s : CPU) : DataGrants logFinish s := ⟨rfl, rfl, trivial⟩
theorem log_continues_without_data (s : CPU) : DataGrants logContinue s := ⟨rfl, rfl, trivial⟩
theorem reverse_guard_without_data (s : CPU) : DataGrants reverseFinish s := ⟨rfl, trivial⟩
theorem reverse_body_without_data (s : CPU) : DataGrants reverseBody s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
theorem zero_without_data (s : CPU) : DataGrants [zeroSize] s := ⟨rfl, trivial⟩
theorem setup_log_without_data (s : CPU) : DataGrants setupLog s := ⟨rfl, rfl, trivial⟩
theorem setup_index_without_data (s : CPU) : DataGrants setupIndex s := ⟨rfl, rfl, trivial⟩
theorem setup_reverse_without_data (s : CPU) : DataGrants setupReverse s := ⟨rfl, rfl, rfl, trivial⟩
theorem paired_without_data (s : CPU) : DataGrants [paired] s := ⟨rfl, trivial⟩
theorem addresses_without_data (s : CPU) : DataGrants addresses s := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
theorem advance_without_data (s : CPU) : DataGrants advance s := ⟨rfl, rfl, trivial⟩
theorem return_without_data (s : CPU) : DataGrants [returnOp] s := ⟨rfl, trivial⟩

theorem log_middle (s : CPU) (nonzero : s.reg 6#5 >>> (1 : Nat) ≠ 0#64) :
    (execute logFinish s).pc = s.pc + 8#64 := by
  have zero (u : CPU) : u.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero u
  simp (config := {decide := true}) [logFinish, logStep, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero, nonzero, BitVec.add_assoc]

theorem reverse_middle (s : CPU) (nonzero : s.reg 16#5 ≠ 0#64) :
    (execute reverseFinish s).pc = s.pc + 4#64 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [reverseFinish, reverseStep, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
    Crypto.RISCV64.CPU.advance, zero, nonzero, BitVec.add_assoc]

private theorem log_split : logStep = logFinish ++ logContinue := rfl
private theorem reverse_split : reverseStep = reverseFinish ++ reverseBody := rfl

theorem log_replay {base : Addr} (bits : Nat) (s : CPU)
    (location : s.pc = base + 6#64) (image : loaded riscvInstructions base s)
    (grants : CodeGrants riscvInstructions base s) (fits : bits < 64)
    (counter : s.reg 6#5 = BitVec.ofNat 64 (2 ^ bits)) :
    ∃ events, Replay riscvInstructions base s (logCode bits) events (runLog bits s) := by
  induction bits generalizing s with
  | zero =>
    exact fragment_replay log_guard_checked location image grants (log_finishes_without_data s)
  | succ bits ih =>
    obtain ⟨_, first⟩ := fragment_replay log_guard_checked location image grants (log_finishes_without_data s)
    let mid := execute logFinish s
    have power : 2 ^ (bits + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) fits
    have shifted : s.reg 6#5 >>> (1 : Nat) = BitVec.ofNat 64 (2 ^ bits) := by
      rw [counter, shift_one _ power, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have nonzero : s.reg 6#5 >>> (1 : Nat) ≠ 0#64 := by
      rw [shifted]
      intro zero
      have small : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have nan := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, BitVec.toNat_zero] at nan
      exact (Nat.ne_of_gt (by positivity : 0 < 2 ^ bits)) nan
    have midPC : mid.pc = base + 14#64 := by
      rw [log_middle s nonzero, location, BitVec.add_assoc]
      rfl
    obtain ⟨code, exec⟩ := first.keeps_code image grants
    obtain ⟨_, increment⟩ := fragment_replay log_body_checked midPC code exec (log_continues_without_data mid)
    have step := first.append increment
    rw [← execute_append, ← log_split] at step
    obtain ⟨nextCode, nextExec⟩ := step.keeps_code image grants
    obtain ⟨atLoop, nextPending, _, _⟩ := log_continue s nonzero
    obtain ⟨_, tail⟩ := ih (execute logStep s) (atLoop.trans location) nextCode nextExec (by omega)
      (nextPending.trans shifted)
    rw [show logCode (bits + 1) = logStep ++ logCode bits from rfl, runLog, repeatReverse.eq_2]
    exact ⟨_, step.append tail⟩

theorem reverse_replay {base : Addr} (bits : Nat) (s : CPU)
    (location : s.pc = base + 28#64) (image : loaded riscvInstructions base s)
    (grants : CodeGrants riscvInstructions base s) (fits : bits < 2 ^ 64)
    (counter : s.reg 16#5 = BitVec.ofNat 64 bits) :
    ∃ events, Replay riscvInstructions base s (reverseCode bits) events (runReverse bits s) := by
  induction bits generalizing s with
  | zero =>
    exact fragment_replay reverse_guard_checked location image grants (reverse_guard_without_data s)
  | succ bits ih =>
    obtain ⟨_, guard⟩ := fragment_replay reverse_guard_checked location image grants (reverse_guard_without_data s)
    let mid := execute reverseFinish s
    obtain ⟨subtract, positive, _⟩ := Crypto.KzgCellIndices.count_successor bits fits
    have nonzero : s.reg 16#5 ≠ 0#64 := fun zero => positive (counter.symm.trans zero)
    have midPC : mid.pc = base + 32#64 := by
      rw [reverse_middle s nonzero, location, BitVec.add_assoc]
      rfl
    obtain ⟨code, exec⟩ := guard.keeps_code image grants
    obtain ⟨_, appendBit⟩ := fragment_replay reverse_body_checked midPC code exec (reverse_body_without_data mid)
    have step := guard.append appendBit
    rw [← execute_append, ← reverse_split] at step
    obtain ⟨nextCode, nextExec⟩ := step.keeps_code image grants
    obtain ⟨atLoop, _, nextPending, _, _⟩ := reverse_continue s nonzero
    have count : (execute reverseStep s).reg 16#5 = BitVec.ofNat 64 bits :=
      nextPending.trans ((congrArg (· - 1#64) counter).trans subtract)
    obtain ⟨_, tail⟩ := ih (execute reverseStep s) (atLoop.trans location) nextCode nextExec (by omega) count
    rw [show reverseCode (bits + 1) = reverseStep ++ reverseCode bits from rfl, runReverse, repeatReverse.eq_2]
    exact ⟨_, step.append tail⟩

end Crypto.KzgBitReversal.RISCV64
