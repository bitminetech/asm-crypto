import Proofs.BlsFastVerify.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Crypto.BlsFastVerify.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

open Crypto.BlsFastVerify.Image

inductive CallSite where
  | aggregate | compress | core

def CallSite.offset : CallSite → Nat
  | .aggregate => 52
  | .compress => 66
  | .core => 82

def CallSite.start : CallSite → Nat
  | .aggregate => 42
  | .compress => 58
  | .core => 70

def CallSite.index : CallSite → Nat
  | .aggregate => 20
  | .compress => 25
  | .core => 28

def CallSite.delta : CallSite → Int
  | .aggregate => riscvAggregateDelta
  | .compress => riscvCompressDelta
  | .core => riscvCoreDelta

def CallSite.arguments : CallSite → List Op
  | .aggregate => aggregateArgs
  | .compress => compressArgs
  | .core => coreArgs

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .aggregate => fun s => s.reg 9#5
  | .compress => fun s => s.reg 22#5 + (-192#64)
  | .core => fun s => s.reg 22#5 + (-48#64)

def CallSite.second : CallSite → CPU → Addr
  | .aggregate => fun s => s.reg 2#5
  | .compress => fun s => s.reg 22#5 + (-48#64)
  | .core => fun s => s.reg 18#5

def CallSite.third : CallSite → CPU → Addr
  | .aggregate => fun s => s.reg 12#5
  | .compress => fun s => s.reg 12#5
  | .core => fun s => s.reg 19#5

def CallSite.fourth : CallSite → CPU → Addr
  | .aggregate => fun s => s.reg 13#5
  | .compress => fun s => s.reg 13#5
  | .core => fun s => s.reg 20#5

def CallSite.fifth : CallSite → CPU → Addr
  | .aggregate => fun s => s.reg 14#5
  | .compress => fun s => s.reg 14#5
  | .core => fun s => s.reg 21#5

def CallSite.temp : CallSite → CPU → Addr
  | .aggregate => fun s => s.reg 2#5 + 192#64
  | .compress => fun s => s.reg 22#5
  | .core => fun s => s.reg 22#5

def CallSite.slot (_site : CallSite) (s : CPU) : Addr := s.reg 21#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  fourth : t.reg 13#5 = site.fourth s
  fifth : t.reg 14#5 = site.fifth s
  temp : t.reg 22#5 = site.temp s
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
      CallSite.fourth, CallSite.fifth, CallSite.temp, CallSite.slot, CallSite.arguments, aggregateArgs, compressArgs, coreArgs,
      CallSite.offset, CallSite.start, Crypto.BlsFastVerify.RISCV64.scalar, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance,
      pc_put, pc_advance, BitVec.add_assoc]

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsFastVerify.RISCV64
