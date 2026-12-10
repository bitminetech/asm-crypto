import Proofs.BlsG1Add.RISCVStandardCode
import Proofs.BlsG1Add.RISCVEntry
import Proofs.BlsG1Add.StandardMemory

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_advance pc_put)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.BlsG1Add.RISCV64 (address inputAddress)

def argumentBytes (stage : Stage) : Nat := ((arguments stage).map Op.width).sum

def operandAddress (s : CPU) : Operand → Addr
  | .first i => s.reg 9 + BitVec.ofNat 64 (48*i.val)
  | .second i => s.reg 18 + BitVec.ofNat 64 (48*i.val)
  | .temporary i => s.reg 2 + BitVec.ofNat 64 (48*i.val)

def prepared (stage : Stage) (s : CPU) := execute (arguments stage) s

structure Arguments (stage : Stage) (s t : CPU) : Prop where
  output : t.reg 12 = operandAddress s (.temporary stage.output)
  left : t.reg 10 = operandAddress s stage.left
  right : t.reg 11 = operandAddress s stage.right
  firstPointer : t.reg 9 = s.reg 9
  secondPointer : t.reg 18 = s.reg 18
  outPointer : t.reg 19 = s.reg 19
  workspace : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (argumentBytes stage)

private theorem address_step (s : CPU) (r : Reg) (operand : Operand) :
    (address r operand).step s = (s.advance (address r operand).width).put r (operandAddress s operand) := by
  cases operand with
  | first i =>
    by_cases zero : i.val = 0
    · simp [address, inputAddress, operandAddress, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
        zero, show s.reg 0#5 = 0#64 from reg_zero s]
    · simp [address, inputAddress, operandAddress, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
        zero]
  | second i =>
    by_cases zero : i.val = 0
    · simp [address, inputAddress, operandAddress, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
        zero, show s.reg 0#5 = 0#64 from reg_zero s]
    · simp [address, inputAddress, operandAddress, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
        zero]
  | temporary i =>
    by_cases zero : i.val = 0
    · simp [address, operandAddress, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
        zero, show s.reg 0#5 = 0#64 from reg_zero s]
    · simp [address, operandAddress, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
        zero]

theorem argument_effect (stage : Stage) (s : CPU) : Arguments stage s (prepared stage s) := by
  have preparedForm : prepared stage s =
      (address 12 (.temporary stage.output)).step ((address 11 stage.right).step ((address 10 stage.left).step s)) := rfl
  rw [preparedForm, address_step, address_step, address_step]
  rcases stage with ⟨_, _, a, b⟩
  cases a <;> cases b <;> constructor <;>
    simp [operandAddress, reg_put, reg_advance, pc_put, pc_advance,
      argumentBytes, arguments, BitVec.ofNat_add, BitVec.add_assoc]


def entered (stage : Stage) (offset : Nat) (s : CPU) : CPU := (Crypto.BlsG1Add.RISCV64.linkedCall (delta stage.operation) offset).step (prepared stage s)

theorem call_effect (base : Addr) (stage : Stage) (offset : Nat) (s : CPU)
    (pc : (prepared stage s).pc = base + BitVec.ofNat 64 offset) :
    let t := entered stage offset s
    t.pc = base + BitVec.ofInt 64 (delta stage.operation) ∧
    t.reg 1 = base + BitVec.ofNat 64 (offset+4) ∧ t.mem = s.mem := by
  have moved := argument_effect stage s
  have displacement : (BitVec.ofNat 64 offset) + BitVec.ofInt 64 (delta stage.operation-offset) =
      BitVec.ofInt 64 (delta stage.operation) := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  constructor
  · change (prepared stage s).pc + _ = _
    rw [pc, BitVec.add_assoc, displacement]
  · constructor
    · change ((prepared stage s).put 1 ((prepared stage s).pc+4#64)).reg 1 = _
      rw [reg_put, pc]
      simp [BitVec.ofNat_add, BitVec.add_assoc]
    · exact moved.memory

end Crypto.BlsG1Add.Standard.RISCV64
