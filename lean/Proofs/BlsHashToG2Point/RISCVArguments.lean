import Proofs.BlsHashToG2Point.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

inductive CallSite where
  | xmd | field0 | field1 | field2 | field3
  | swu0 | swu1 | iso0 | iso1 | add | clear

def CallSite.offset : CallSite → Nat
  | .xmd => 74
  | .field0 => 86
  | .field1 => 98
  | .field2 => 110
  | .field3 => 122
  | .swu0 => 134
  | .swu1 => 148
  | .iso0 => 162
  | .iso1 => 174
  | .add => 190
  | .clear => 204

def CallSite.start : CallSite → Nat
  | .xmd => 74
  | .field0 => 78
  | .field1 => 90
  | .field2 => 102
  | .field3 => 114
  | .swu0 => 126
  | .swu1 => 140
  | .iso0 => 154
  | .iso1 => 166
  | .add => 178
  | .clear => 194

def CallSite.index : CallSite → Nat
  | .xmd => 27
  | .field0 => 28
  | .field1 => 31
  | .field2 => 34
  | .field3 => 37
  | .swu0 => 40
  | .swu1 => 44
  | .iso0 => 48
  | .iso1 => 51
  | .add => 54
  | .clear => 58

def CallSite.delta : CallSite → Int
  | .xmd => riscvXmdDelta
  | .field0 => riscvFieldDelta
  | .field1 => riscvFieldDelta
  | .field2 => riscvFieldDelta
  | .field3 => riscvFieldDelta
  | .swu0 => riscvSwuDelta
  | .swu1 => riscvSwuDelta
  | .iso0 => riscvIsoDelta
  | .iso1 => riscvIsoDelta
  | .add => riscvAddDelta
  | .clear => riscvClearDelta

def CallSite.arguments : CallSite → List Op
  | .xmd => []
  | .field0 => [address 10 19 32, address 11 19 1704]
  | .field1 => [address 10 19 96, address 11 19 1752]
  | .field2 => [address 10 19 160, address 11 19 352]
  | .field3 => [address 10 19 224, address 11 19 400]
  | .swu0 => [address 10 19 448, address 11 19 1704]
  | .swu1 => [address 10 19 640, address 11 19 352]
  | .iso0 => [address 10 19 448, address 11 19 832]
  | .iso1 => [address 10 19 640, address 11 19 1120]
  | .add => [address 10 19 832, address 11 19 1120, address 12 19 448]
  | .clear => [address 10 19 448, address 11 19 1704, address 12 20 0]

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .xmd => fun s => s.reg 10#5
  | .field0 => fun s => s.reg 19#5 + 32
  | .field1 => fun s => s.reg 19#5 + 96
  | .field2 => fun s => s.reg 19#5 + 160
  | .field3 => fun s => s.reg 19#5 + 224
  | .swu0 => fun s => s.reg 19#5 + 448
  | .swu1 => fun s => s.reg 19#5 + 640
  | .iso0 => fun s => s.reg 19#5 + 448
  | .iso1 => fun s => s.reg 19#5 + 640
  | .add => fun s => s.reg 19#5 + 832
  | .clear => fun s => s.reg 19#5 + 448

def CallSite.second : CallSite → CPU → Addr
  | .xmd => fun s => s.reg 11#5
  | .field0 => fun s => s.reg 19#5 + 1704
  | .field1 => fun s => s.reg 19#5 + 1752
  | .field2 => fun s => s.reg 19#5 + 352
  | .field3 => fun s => s.reg 19#5 + 400
  | .swu0 => fun s => s.reg 19#5 + 1704
  | .swu1 => fun s => s.reg 19#5 + 352
  | .iso0 => fun s => s.reg 19#5 + 832
  | .iso1 => fun s => s.reg 19#5 + 1120
  | .add => fun s => s.reg 19#5 + 1120
  | .clear => fun s => s.reg 19#5 + 1704

def CallSite.third : CallSite → CPU → Addr
  | .xmd => fun s => s.reg 12#5
  | .field0 => fun s => s.reg 12#5
  | .field1 => fun s => s.reg 12#5
  | .field2 => fun s => s.reg 12#5
  | .field3 => fun s => s.reg 12#5
  | .swu0 => fun s => s.reg 12#5
  | .swu1 => fun s => s.reg 12#5
  | .iso0 => fun s => s.reg 12#5
  | .iso1 => fun s => s.reg 12#5
  | .add => fun s => s.reg 19#5 + 448
  | .clear => fun s => s.reg 20#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  work : t.reg 19#5 = s.reg 19#5
  point : t.reg 20#5 = s.reg 20#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (site : CallSite) (s : CPU) :
    Prepared site s (execute site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third, CallSite.arguments,
      CallSite.offset, CallSite.start, address, move, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance,
      pc_put, pc_advance, BitVec.add_assoc]

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsHashToG2Point.RISCV64
