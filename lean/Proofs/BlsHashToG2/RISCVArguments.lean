import Proofs.BlsHashToG2.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Crypto.BlsHashToG2.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

inductive CallSite where
  | point | affine | x0 | x1 | y0 | y1

def CallSite.offset : CallSite → Nat
  | .point => 72
  | .affine => 112
  | .x0 => 120
  | .x1 => 130
  | .y0 => 140
  | .y1 => 150

def CallSite.start : CallSite → Nat
  | .point => 58
  | .affine => 106
  | .x0 => 116
  | .x1 => 124
  | .y0 => 134
  | .y1 => 144

def CallSite.index : CallSite → Nat
  | .point => 25
  | .affine => 41
  | .x0 => 44
  | .x1 => 47
  | .y0 => 50
  | .y1 => 53

def CallSite.delta : CallSite → Int
  | .point => riscvPointDelta
  | .affine => riscvAffineDelta
  | .x0 => riscvEncodeDelta
  | .x1 => riscvEncodeDelta
  | .y0 => riscvEncodeDelta
  | .y1 => riscvEncodeDelta

def CallSite.arguments : CallSite → List Op
  | .point => [address 21 19 8, move 10 9, move 11 18, move 12 21, address 13 21 1416]
  | .affine => [address 10 21 1416, move 11 2]
  | .x0 => [address 10 2 0, address 11 20 0]
  | .x1 => [address 10 2 48, address 11 20 48]
  | .y0 => [address 10 2 96, address 11 20 96]
  | .y1 => [address 10 2 144, address 11 20 144]

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .point => fun s => s.reg 9#5
  | .affine => fun s => s.reg 21#5 + 1416
  | .x0 => fun s => s.reg 2#5 + 0
  | .x1 => fun s => s.reg 2#5 + 48
  | .y0 => fun s => s.reg 2#5 + 96
  | .y1 => fun s => s.reg 2#5 + 144

def CallSite.second : CallSite → CPU → Addr
  | .point => fun s => s.reg 18#5
  | .affine => fun s => s.reg 2#5
  | .x0 => fun s => s.reg 20#5 + 0
  | .x1 => fun s => s.reg 20#5 + 48
  | .y0 => fun s => s.reg 20#5 + 96
  | .y1 => fun s => s.reg 20#5 + 144

def CallSite.third : CallSite → CPU → Addr
  | .point => fun s => s.reg 19#5 + 8
  | .affine => fun s => s.reg 12#5
  | .x0 => fun s => s.reg 12#5
  | .x1 => fun s => s.reg 12#5
  | .y0 => fun s => s.reg 12#5
  | .y1 => fun s => s.reg 12#5

def CallSite.fourth : CallSite → CPU → Addr
  | .point => fun s => s.reg 19#5 + 8 + 1416
  | .affine => fun s => s.reg 13#5
  | .x0 => fun s => s.reg 13#5
  | .x1 => fun s => s.reg 13#5
  | .y0 => fun s => s.reg 13#5
  | .y1 => fun s => s.reg 13#5

def CallSite.slot : CallSite → CPU → Addr
  | .point => fun s => s.reg 19#5 + 8
  | .affine => fun s => s.reg 21#5
  | .x0 => fun s => s.reg 21#5
  | .x1 => fun s => s.reg 21#5
  | .y0 => fun s => s.reg 21#5
  | .y1 => fun s => s.reg 21#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  fourth : t.reg 13#5 = site.fourth s
  slot : t.reg 21#5 = site.slot s
  point : t.reg 20#5 = s.reg 20#5
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (site : CallSite) (s : CPU) :
    Prepared site s (execute site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.slot, CallSite.arguments,
      CallSite.offset, CallSite.start, address, move, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance,
      pc_put, pc_advance, BitVec.add_assoc]
  rfl

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsHashToG2.RISCV64
