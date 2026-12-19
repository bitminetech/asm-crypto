import Proofs.BlsCoreVerify.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Crypto.BlsCoreVerify.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

open Crypto.BlsCoreVerify.Image

inductive CallSite where
  | parse | group | validate | negate | hash | pair

def CallSite.offset : CallSite → Nat
  | .parse => 48
  | .group => 60
  | .validate => 76
  | .negate => 90
  | .hash => 112
  | .pair => 202

def CallSite.start : CallSite → Nat
  | .parse => 42
  | .group => 54
  | .validate => 70
  | .negate => 82
  | .hash => 94
  | .pair => 194

def CallSite.index : CallSite → Nat
  | .parse => 20
  | .group => 24
  | .validate => 29
  | .negate => 33
  | .hash => 36
  | .pair => 67

def CallSite.delta : CallSite → Int
  | .parse => riscvUncompressDelta
  | .group => riscvSubgroupDelta
  | .validate => riscvValidateDelta
  | .negate => riscvNegDelta
  | .hash => riscvHashDelta
  | .pair => riscvPairingDelta

def CallSite.arguments : CallSite → List Op
  | .parse => [move 10 19,address 11 20 152]
  | .group => [address 10 20 152,move 11 2]
  | .validate => [move 10 9,address 11 20 584]
  | .negate => [address 10 20 584,address 11 20 440]
  | .hash => [move 10 18,insn (.auipc 11 20480) 4,insn (.addi 11 11 120#64) 4,
      address 12 20 880,address 13 20 584]
  | .pair => [move 10 20,address 11 20 880,move 12 21]

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .parse => fun s => s.reg 19#5
  | .group => fun s => s.reg 20#5 + 152
  | .validate => fun s => s.reg 9#5
  | .negate => fun s => s.reg 20#5 + 584
  | .hash => fun s => s.reg 18#5
  | .pair => fun s => s.reg 20#5

def CallSite.second : CallSite → CPU → Addr
  | .parse => fun s => s.reg 20#5 + 152
  | .group => fun s => s.reg 2#5
  | .validate => fun s => s.reg 20#5 + 584
  | .negate => fun s => s.reg 20#5 + 440
  | .hash => fun s => s.pc + 20602
  | .pair => fun s => s.reg 20#5 + 880

def CallSite.third : CallSite → CPU → Addr
  | .parse => fun s => s.reg 12#5
  | .group => fun s => s.reg 12#5
  | .validate => fun s => s.reg 12#5
  | .negate => fun s => s.reg 12#5
  | .hash => fun s => s.reg 20#5 + 880
  | .pair => fun s => s.reg 21#5

def CallSite.fourth : CallSite → CPU → Addr
  | .parse => fun s => s.reg 13#5
  | .group => fun s => s.reg 13#5
  | .validate => fun s => s.reg 13#5
  | .negate => fun s => s.reg 13#5
  | .hash => fun s => s.reg 20#5 + 584
  | .pair => fun s => s.reg 13#5

def CallSite.slot (_site : CallSite) (s : CPU) : Addr := s.reg 21#5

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
      CallSite.offset, CallSite.start, insn, address, move, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance,
      pc_put, pc_advance, BitVec.add_assoc]
  all_goals rfl

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsCoreVerify.RISCV64
