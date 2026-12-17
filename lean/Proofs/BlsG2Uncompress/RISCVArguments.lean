import Proofs.BlsG2Uncompress.RISCVParserSetup

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

inductive CallSite where
  | parseHigh | parseLow | square | cube | add | sqrt | sign | negate

def CallSite.offset : CallSite → Nat
  | .parseHigh => 0x142
  | .parseLow => 0x14c
  | .square => 0x156
  | .cube => 0x160
  | .add => 0x170
  | .sqrt => 0x178
  | .sign => 0x182
  | .negate => 0x1e8

def CallSite.start : CallSite → Nat
  | .parseHigh => 0x13e
  | .parseLow => 0x148
  | .square => 0x152
  | .cube => 0x15a
  | .add => 0x164
  | .sqrt => 0x174
  | .sign => 0x17e
  | .negate => 0x1e2

def CallSite.delta : CallSite → Int
  | .parseHigh => riscvFromBytesDelta
  | .parseLow => riscvFromBytesDelta
  | .square => riscvSquareDelta
  | .cube => riscvMulDelta
  | .add => riscvAddDelta
  | .sqrt => riscvSqrtDelta
  | .sign => riscvSignBitDelta
  | .negate => riscvNegDelta

def CallSite.index : CallSite → Nat
  | .parseHigh => 98
  | .parseLow => 102
  | .square => 106
  | .cube => 109
  | .add => 113
  | .sqrt => 118
  | .sign => 122
  | .negate => 155

def CallSite.arguments : CallSite → List Op
  | .parseHigh => parserSetup true
  | .parseLow => parserSetup false
  | .square => [address 10 2 0, address 11 2 192]
  | .cube => [address 10 2 192, address 11 2 0, address 12 2 288]
  | .add => [address 10 2 288, insn (.auipc 11 0x7000) 4, insn (.addi 11 11 0x7aa) 4, address 12 2 192]
  | .sqrt => [address 10 2 192, address 11 2 96]
  | .sign => [address 10 2 96, address 11 2 384]
  | .negate => [address 10 2 96, address 11 18 96]

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .parseHigh => fun s => s.reg 2#5 + 288
  | .parseLow => fun s => s.reg 2#5 + 336
  | .square => fun s => s.reg 2#5
  | .cube => fun s => s.reg 2#5 + 192
  | .add => fun s => s.reg 2#5 + 288
  | .sqrt => fun s => s.reg 2#5 + 192
  | .sign => fun s => s.reg 2#5 + 96
  | .negate => fun s => s.reg 2#5 + 96

def CallSite.second : CallSite → CPU → Addr
  | .parseHigh => fun s => s.reg 2#5 + 48
  | .parseLow => fun s => s.reg 2#5
  | .square => fun s => s.reg 2#5 + 192
  | .cube => fun s => s.reg 2#5
  | .add => fun s => s.pc + BitVec.ofNat 64 (riscvTwistDelta - 0x164)
  | .sqrt => fun s => s.reg 2#5 + 96
  | .sign => fun s => s.reg 2#5 + 384
  | .negate => fun s => s.reg 18#5 + 96

def CallSite.third : CallSite → CPU → Addr
  | .cube => fun s => s.reg 2#5 + 288
  | .add => fun s => s.reg 2#5 + 192
  | _ => fun s => s.reg 12#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (site : CallSite) (s : CPU) :
    Prepared site s (execute site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third, CallSite.arguments,
      CallSite.offset, CallSite.start, parserSetup, address, move, insn, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance,
      pc_put, pc_advance, BitVec.add_assoc, riscvTwistDelta]
  exact reg_zero s

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsG2Uncompress.RISCV64
