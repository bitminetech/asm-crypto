import Proofs.BlsFpPow.RISCVStandardAccumulatorCode
import Proofs.BlsFpPow.RISCVStandardTableState

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

macro "argument_fields" : tactic =>
  `(tactic| simp (config := {decide := true}) [execute, leadingArgs, multiplyArgs, squareArgs, outputArgs, digitOffset,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.CPU.reg, Vector.getElem_set, source, target, BitVec.add_assoc])

theorem output_pointers (s : CPU) :
    PreparedSeed s (execute outputArgs s) 6 (s.reg 2#5) (s.reg 9#5) := by
  constructor <;> argument_fields

theorem leading_keeps_counter (s : CPU) : (execute leadingArgs s).reg 19#5 = s.reg 19#5 := by
  argument_fields

theorem leading_pointers (s : CPU) (n : Fin 16) (digit : s.reg 21#5 = BitVec.ofNat 64 n.val) :
    PreparedSeed s (execute leadingArgs s) 22 (tableAddress s n.val) (s.reg 2#5) := by
  constructor <;> argument_fields
  have digitReg : s.regs[21] = BitVec.ofNat 64 n.val := digit
  have fits : n.val < 2 ^ 64 := by have := n.isLt; omega
  have converted : (BitVec.ofNat 64 n.val).toNat * 48 = 48 * n.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mul_comm n.val 48]
  rw [digitReg, converted]
  change s.reg 2#5 + (BitVec.ofNat 64 (48 * n.val) + 48#64) = tableAddress s n.val
  rw [tableAddress, Nat.mul_add, BitVec.ofNat_add]

structure RoundArguments (s out : CPU) (destAddr leftAddr other : Addr) (length : Nat) : Prop where
  dest : out.reg 12#5 = destAddr
  left : out.reg 10#5 = leftAddr
  right : out.reg 11#5 = other
  pc : out.pc = s.pc + BitVec.ofNat 64 length
  stack : out.reg 2#5 = s.reg 2#5
  index : out.reg 19#5 = s.reg 19#5
  output : out.reg 9#5 = s.reg 9#5
  exponent : out.reg 18#5 = s.reg 18#5
  memory : out.mem = s.mem

theorem square_pointers (site : SquareSite) (s : CPU) :
    RoundArguments s (execute (squareArgs site) s)
      (if site.val % 2 = 0 then s.reg 2#5 + 48#64 else s.reg 2#5)
      (if site.val % 2 = 0 then s.reg 2#5 else s.reg 2#5 + 48#64)
      (if site.val % 2 = 0 then s.reg 2#5 else s.reg 2#5 + 48#64) 6 := by
  fin_cases site <;> constructor <;> argument_fields

theorem multiply_pointers (s : CPU) (n : Fin 16) (digit : s.reg 21#5 = BitVec.ofNat 64 n.val) :
    RoundArguments s (execute multiplyArgs s) (s.reg 2#5 + 48#64) (s.reg 2#5) (tableAddress s n.val) 20 := by
  constructor <;> argument_fields
  have digitReg : s.regs[21] = BitVec.ofNat 64 n.val := digit
  have fits : n.val < 2 ^ 64 := by have := n.isLt; omega
  have converted : (BitVec.ofNat 64 n.val).toNat * 48 = 48 * n.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mul_comm n.val 48]
  rw [digitReg, converted]
  change s.reg 2#5 + (BitVec.ofNat 64 (48 * n.val) + 48#64) = tableAddress s n.val
  rw [tableAddress, Nat.mul_add, BitVec.ofNat_add]

end Crypto.BlsFpPow.RISCV64.Standard
