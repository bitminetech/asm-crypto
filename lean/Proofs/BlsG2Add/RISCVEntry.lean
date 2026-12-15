import Proofs.BlsG2Add.RISCVSchedule
import Proofs.BlsG2Double.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_advance pc_put)
open Crypto.Poly1305.RISCV64 (Op execute scalar)

theorem scalar_add (s : CPU) (d x y : Reg) (width : Nat) :
    (scalar (.add d x y) width).step s = (s.advance width).put d (s.reg x+s.reg y) := rfl

private theorem scalar_addi (s : CPU) (d x : Reg) (imm : Addr) (width : Nat) :
    (scalar (.addi d x imm) width).step s = (s.advance width).put d (s.reg x + imm) := rfl

private theorem scalar_add_width (d x y : Reg) (width : Nat) :
    (scalar (.add d x y) width).width = width := rfl

private theorem scalar_addi_width (d x : Reg) (imm : Addr) (width : Nat) :
    (scalar (.addi d x imm) width).width = width := rfl

def operandAddress (s : CPU) : Operand → Addr
  | .first i => s.reg 9 + BitVec.ofNat 64 (96 * i.val)
  | .second i => s.reg 18 + BitVec.ofNat 64 (96 * i.val)
  | .temporary i => s.reg 2 + BitVec.ofNat 64 (96 * i.val)

def argumentBytes (stage : Stage) : Nat := ((arguments stage).map Op.width).sum

def prepared (stage : Stage) (s : CPU) := execute (arguments stage) s

structure Arguments (stage : Stage) (s t : CPU) : Prop where
  output : (if stage.callee = .square then t.reg 11 else t.reg 12) = operandAddress s (.temporary stage.output)
  left : t.reg 10 = operandAddress s stage.left
  right : stage.callee ≠ .square → t.reg 11 = operandAddress s stage.right
  firstPointer : t.reg 9 = s.reg 9
  secondPointer : t.reg 18 = s.reg 18
  outPointer : t.reg 19 = s.reg 19
  projX : t.reg 20 = s.reg 20
  projY : t.reg 21 = s.reg 21
  workspace : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (argumentBytes stage)

private theorem address_step (s : CPU) (r : Reg) (operand : Operand) :
    (address r operand).step s = (s.advance (address r operand).width).put r (operandAddress s operand) := by
  cases operand with
  | first i | second i | temporary i =>
    by_cases zero : i.val = 0 <;>
      simp [address,operandAddress,zero,scalar_add,scalar_addi,scalar_add_width,scalar_addi_width,
        show s.reg 0#5 = 0#64 from reg_zero s]

theorem argument_effect (stage : Stage) (s : CPU) : Arguments stage s (prepared stage s) := by
  by_cases unary : stage.callee = .square
  · have form : prepared stage s =
        (address 11 (.temporary stage.output)).step ((address 10 stage.left).step s) := by
      simp only [prepared, arguments, unary, if_true, List.append_nil]
      rfl
    rw [form, address_step, address_step]
    rcases stage with ⟨op, out, a, b⟩
    cases a <;> constructor <;>
      simp [operandAddress, reg_put, reg_advance, pc_put, pc_advance,
        argumentBytes, unary, arguments, BitVec.ofNat_add, BitVec.add_assoc]
  · have form : prepared stage s =
        (address 12 (.temporary stage.output)).step ((address 11 stage.right).step ((address 10 stage.left).step s)) := by
      simp [prepared, arguments, unary]
      rfl
    rw [form, address_step, address_step, address_step]
    rcases stage with ⟨op, out, a, b⟩
    cases a <;> cases b <;> constructor <;>
      simp [operandAddress, reg_put, reg_advance, pc_put, pc_advance,
        argumentBytes, unary, arguments, BitVec.ofNat_add, BitVec.add_assoc]

def entered (stage : Stage) (offset : Nat) (s : CPU) : CPU := (call stage offset).step (prepared stage s)

theorem call_effect (base : Addr) (stage : Stage) (offset : Nat) (s : CPU)
    (pc : (prepared stage s).pc = base + BitVec.ofNat 64 offset) :
    let t := entered stage offset s
    t.pc = base + BitVec.ofInt 64 (delta stage.callee) ∧
    t.reg 1 = base + BitVec.ofNat 64 (offset+4) ∧ t.mem = s.mem := by
  have moved := argument_effect stage s
  have displacement : (BitVec.ofNat 64 offset) + BitVec.ofInt 64 (delta stage.callee-offset) =
      BitVec.ofInt 64 (delta stage.callee) := by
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

end Crypto.BlsG2Add.RISCV64
