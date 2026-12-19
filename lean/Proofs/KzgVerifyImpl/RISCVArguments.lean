import Proofs.KzgVerifyImpl.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

open Crypto.KzgVerifyImpl.Image

inductive CallSite where
  | negY | canonY | mulP | addP | negH | negZ | canonZ | mulQ | addQ | pairing
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .negY => 46
  | .canonY => 58
  | .mulP => 144
  | .addP => 158
  | .negH => 258
  | .negZ => 298
  | .canonZ => 310
  | .mulQ => 414
  | .addQ => 428
  | .pairing => 446

def CallSite.start : CallSite → Nat
  | .negY => 38
  | .canonY => 50
  | .mulP => 132
  | .addP => 148
  | .negH => 250
  | .negZ => 290
  | .canonZ => 302
  | .mulQ => 402
  | .addQ => 418
  | .pairing => 438

def CallSite.index : CallSite → Nat
  | .negY => 18
  | .canonY => 21
  | .mulP => 46
  | .addP => 50
  | .negH => 82
  | .negZ => 94
  | .canonZ => 97
  | .mulQ => 128
  | .addQ => 132
  | .pairing => 138

def CallSite.delta : CallSite → Int
  | .negY => riscvNegDelta
  | .canonY => riscvCanonicalDelta
  | .mulP => riscvG1MulDelta
  | .addP => riscvG1AddDelta
  | .negH => riscvFp2NegDelta
  | .negZ => riscvNegDelta
  | .canonZ => riscvCanonicalDelta
  | .mulQ => riscvG2MulDelta
  | .addQ => riscvG2AddDelta
  | .pairing => riscvPairingDelta

def CallSite.arguments : CallSite → List Op
  | .negY => [address 10 18 320, address 11 18 1256]
  | .canonY => [address 10 18 1256, address 11 18 352]
  | .mulP => [address 10 20 8, address 11 18 352, address 12 18 1256]
  | .addP => [move 10 18, address 11 18 1256, address 12 20 8]
  | .negH => [address 10 5 96, address 11 20 248]
  | .negZ => [address 10 18 288, address 11 18 1256]
  | .canonZ => [address 10 18 1256, address 11 18 352]
  | .mulQ => [address 10 20 584, address 11 18 352, address 12 18 1256]
  | .addQ => [move 10 9, address 11 18 1256, address 12 20 584]
  | .pairing => [move 10 20, address 11 18 1256, move 12 19]

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .negY => fun s => s.reg 18#5 + 320
  | .canonY => fun s => s.reg 18#5 + 1256
  | .mulP => fun s => s.reg 20#5 + 8
  | .addP => fun s => s.reg 18#5
  | .negH => fun s => s.reg 5#5 + 96
  | .negZ => fun s => s.reg 18#5 + 288
  | .canonZ => fun s => s.reg 18#5 + 1256
  | .mulQ => fun s => s.reg 20#5 + 584
  | .addQ => fun s => s.reg 9#5
  | .pairing => fun s => s.reg 20#5

def CallSite.second : CallSite → CPU → Addr
  | .negY => fun s => s.reg 18#5 + 1256
  | .canonY => fun s => s.reg 18#5 + 352
  | .mulP => fun s => s.reg 18#5 + 352
  | .addP => fun s => s.reg 18#5 + 1256
  | .negH => fun s => s.reg 20#5 + 248
  | .negZ => fun s => s.reg 18#5 + 1256
  | .canonZ => fun s => s.reg 18#5 + 352
  | .mulQ => fun s => s.reg 18#5 + 352
  | .addQ => fun s => s.reg 18#5 + 1256
  | .pairing => fun s => s.reg 18#5 + 1256

def CallSite.third : CallSite → CPU → Addr
  | .negY => fun s => s.reg 12#5
  | .canonY => fun s => s.reg 12#5
  | .mulP => fun s => s.reg 18#5 + 1256
  | .addP => fun s => s.reg 20#5 + 8
  | .negH => fun s => s.reg 12#5
  | .negZ => fun s => s.reg 12#5
  | .canonZ => fun s => s.reg 12#5
  | .mulQ => fun s => s.reg 18#5 + 1256
  | .addQ => fun s => s.reg 20#5 + 584
  | .pairing => fun s => s.reg 19#5

def CallSite.fourth : CallSite → CPU → Addr
  | .negY => fun s => s.reg 13#5
  | .canonY => fun s => s.reg 13#5
  | .mulP => fun s => s.reg 13#5
  | .addP => fun s => s.reg 13#5
  | .negH => fun s => s.reg 13#5
  | .negZ => fun s => s.reg 13#5
  | .canonZ => fun s => s.reg 13#5
  | .mulQ => fun s => s.reg 13#5
  | .addQ => fun s => s.reg 13#5
  | .pairing => fun s => s.reg 13#5

def CallSite.slot (_site : CallSite) (s : CPU) : Addr := s.reg 19#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  fourth : t.reg 13#5 = site.fourth s
  slot : t.reg 19#5 = site.slot s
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
  all_goals rfl

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.Kzg.VerifyImpl.RISCV64
