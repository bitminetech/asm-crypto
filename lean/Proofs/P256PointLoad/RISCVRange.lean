import Proofs.P256PointLoad.RISCVCompare
import Proofs.P256PointLoad.OtherCallLayout

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

def errorStatus : Op := scalar (.addi 10 0 5) 2
def reject (displacement : Addr) : Op := scalar (.branch .eq 5 0 displacement) 4

theorem checks_bound : atOffset 0x1a0 = some errorStatus ∧ atOffset 0x1a2 = some (reject 0x252) ∧
    atOffset 0x31a = some errorStatus ∧ atOffset 0x31c = some (reject 0xd8) := by decide +kernel

structure BranchResult (target : Addr) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 2#64 + (if s.reg 5 = 0#64 then target else 4#64)
  memory : t.mem = s.mem
  status : t.reg 10 = 5#64
  words : comparisonWords t = comparisonWords s
  stack : t.reg 2 = s.reg 2
  pool : t.reg 27 = s.reg 27
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9

private theorem branch_after_cmp (s : CPU) (target : Addr) :
    BranchResult target s (execute [errorStatus, reject target] s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases zeroBorrow : s.reg 5#5 = 0#64 <;>
    constructor <;> simp (config := {decide := true}) [errorStatus, reject, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero, zeroBorrow, comparisonWords, BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance]

structure CheckResult (target : Addr) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 70#64 + (if (comparisonWords s).value < (modulusWordsAt s).value then 4#64 else target)
  memory : t.mem = s.mem
  status : t.reg 10 = 5#64
  words : comparisonWords t = comparisonWords s
  stack : t.reg 2 = s.reg 2
  pool : t.reg 27 = s.reg 27
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9

theorem comparison_path (s : CPU) (target : Addr) :
    CheckResult target s (execute (compareModulus ++ [errorStatus, reject target]) s) := by
  let compared := execute compareModulus s
  have compare := compare_effect s
  have branch := branch_after_cmp compared target
  rw [execute_append]
  refine ⟨?_, branch.memory.trans compare.memory, branch.status, branch.words.trans compare.words,
    branch.stack.trans compare.stack, branch.pool.trans compare.modulus,
    branch.input.trans compare.input, branch.output.trans compare.output⟩
  rw [branch.pc, show compared.pc = _ from compare.pc]
  have accepts : compared.reg 5 ≠ 0#64 ↔ (comparisonWords s).value < (modulusWordsAt s).value := compare_accept s
  by_cases below : (comparisonWords s).value < (modulusWordsAt s).value
  · rw [if_pos below, if_neg (accepts.mpr below), BitVec.add_assoc s.pc 68#64 2#64]
    rfl
  · have rejects : compared.reg 5 = 0#64 := Decidable.byContradiction (fun nz => below (accepts.mp nz))
    rw [if_neg below, if_pos rejects, BitVec.add_assoc s.pc 68#64 2#64]
    rfl

end Crypto.P256.PointLoad.RISCV64
