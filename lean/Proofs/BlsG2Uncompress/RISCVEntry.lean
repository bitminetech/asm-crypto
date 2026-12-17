import Proofs.BlsG2Uncompress.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.HMACSHA256.ARM64 (writeWords)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (scalar op len)

def capture : List Op := (callerEnter 400).map Op.core ++ [move 9 10, move 18 11]

def readHeader : Op := insn (.load .byte 19 9 0) 4

def testCompressed : List Op := [insn (.andi 5 19 128) 4, insn (.branch .eq 5 0 486) 4]
def testInfinity : List Op := [insn (.andi 5 19 64) 4, insn (.branch .eq 5 0 232) 4]
def testInfinityHeader : List Op := [insn (.addi 5 0 192) 4, insn (.branch .ne 19 5 470) 4]

theorem code_entry : code.take 23 =
    capture ++ [readHeader] ++ testCompressed ++ testInfinity ++ testInfinityHeader := by
  decide +kernel

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 512#64
  input : t.reg 9#5 = s.reg 10#5
  output : t.reg 18#5 = s.reg 11#5
  pc : t.pc = s.pc + 32#64
  memory : t.mem = writeWords s.mem (savedBase s)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 400
  let t := Crypto.Poly1305.RISCV64.execute (callerEnter 400) s
  have prepare : execute capture s = execute [move 9 10, move 18 11] t := by
    rw [capture, execute_append, lift_execute]
  have stack : t.reg 2#5 = s.reg 2#5 - 512#64 := by
    change (if 2#5 = 0#5 then 0#64 else t.regs[2]) = _
    rw [regs]
    simp [CPU.put, reservedStack]
  have input : t.reg 10#5 = s.reg 10#5 := by
    change (if 10#5 = 0#5 then 0#64 else t.regs[10]) = _
    rw [regs]
    simp [CPU.put, CPU.reg]
  have output : t.reg 11#5 = s.reg 11#5 := by
    change (if 11#5 = 0#5 then 0#64 else t.regs[11]) = _
    rw [regs]
    simp [CPU.put, CPU.reg]
  change t.pc = _ at pc
  change t.mem = _ at mem
  rw [prepare]
  constructor <;> simp (config := {decide := true}) [execute, move,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, pc_put, pc_advance, reg_advance, stack, input, output, pc, mem, BitVec.add_assoc]
  exact reg_zero t

structure HeaderRead (s t : CPU) : Prop where
  value : t.reg 19#5 = (s.mem.read8 (s.reg 9#5)).zeroExtend 64
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  pc : t.pc = s.pc + 4#64
  memory : t.mem = s.mem

theorem read_header (s : CPU) : HeaderRead s (execute [readHeader] s) := by
  constructor <;> simp (config := {decide := true}) [execute, readHeader, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, reg_put, pc_put, pc_advance, reg_advance]

#print axioms code_entry
#print axioms capture_effect
#print axioms read_header

end Crypto.BlsG2Uncompress.RISCV64
