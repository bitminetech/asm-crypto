import Proofs.KzgFrInverse.RISCVCode
import Proofs.RISCV64.RegisterFrame

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def powerBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvPowerDelta

def placeExponent : List Op :=
  [scalar (.auipc 12#5 0x4000#64) 4, scalar (.addi 12#5 12#5 0x394#64) 4]

def enterPower : Op := .core (Crypto.AES128CTR.RISCV64.aesCall (BitVec.ofInt 64 (riscvPowerDelta - 0x24)))

theorem exact_entry :
    inverseAt 0x1c = some (scalar (.auipc 12#5 0x4000#64) 4) ∧
    inverseAt 0x20 = some (scalar (.addi 12#5 12#5 0x394#64) 4) ∧
    inverseAt 0x24 = some enterPower := by decide +kernel

def run : List Op → CPU → CPU
  | [], s => s
  | op :: tail, s => run tail (op.step s)

theorem exponent_pointer (base : Addr) (s : CPU) (atPair : s.pc = base + 0x1c#64) :
    let ready := run placeExponent s
    ready.pc = base + 0x24#64 ∧ ready.mem = s.mem ∧ ready.reg 12#5 = base + BitVec.ofNat 64 riscvExponentOffset ∧
      ready.reg 10#5 = s.reg 10#5 ∧ ready.reg 11#5 = s.reg 11#5 ∧ ready.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [run, placeExponent, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.aesCall, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.advance, CPU.put, atPair, BitVec.add_assoc, riscvExponentOffset]

theorem call_power (base : Addr) (s : CPU) (atCall : s.pc = base + 0x24#64) :
    let called := enterPower.step s
    called.pc = powerBase base ∧ called.reg 1#5 = base + 0x28#64 ∧
      called.mem = s.mem ∧ called.reg 10#5 = s.reg 10#5 ∧ called.reg 11#5 = s.reg 11#5 ∧
      called.reg 12#5 = s.reg 12#5 ∧ called.reg 2#5 = s.reg 2#5 := by
  have target : 0x24#64 + BitVec.ofInt 64 (riscvPowerDelta - 0x24) = BitVec.ofInt 64 riscvPowerDelta := by
    decide +kernel
  simp (config := {decide := true}) [enterPower, scalar, powerBase,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.aesCall, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.advance, CPU.put, atCall, BitVec.add_assoc, target]

end Crypto.Kzg.FrInverse.RISCV64
