import Proofs.BlsSimpleSwu.RISCVCode
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

inductive CallSite where
  | squareU | scale | squareZ | denom | timesA
  | invZA | exceptionX | negB | invA | ratio
  | invDen | plusOne | normalX | curveOne | rootOne
  | secondX | curveTwo | rootTwo | signU | signY
  | negY

def CallSite.offset : CallSite → Nat
  | .squareU => 72
  | .scale => 84
  | .squareZ => 92
  | .denom => 102
  | .timesA => 142
  | .invZA => 150
  | .exceptionX => 162
  | .negB => 174
  | .invA => 182
  | .ratio => 192
  | .invDen => 200
  | .plusOne => 220
  | .normalX => 230
  | .curveOne => 266
  | .rootOne => 274
  | .secondX => 286
  | .curveTwo => 294
  | .rootTwo => 302
  | .signU => 312
  | .signY => 320
  | .negY => 366

def CallSite.start : CallSite → Nat
  | .squareU => 68
  | .scale => 76
  | .squareZ => 88
  | .denom => 96
  | .timesA => 134
  | .invZA => 146
  | .exceptionX => 154
  | .negB => 168
  | .invA => 178
  | .ratio => 186
  | .invDen => 196
  | .plusOne => 204
  | .normalX => 224
  | .curveOne => 262
  | .rootOne => 270
  | .secondX => 280
  | .curveTwo => 290
  | .rootTwo => 298
  | .signU => 308
  | .signY => 316
  | .negY => 360

def CallSite.index : CallSite → Nat
  | .squareU => 18
  | .scale => 21
  | .squareZ => 25
  | .denom => 28
  | .timesA => 41
  | .invZA => 45
  | .exceptionX => 48
  | .negB => 53
  | .invA => 56
  | .ratio => 59
  | .invDen => 63
  | .plusOne => 66
  | .normalX => 72
  | .curveOne => 85
  | .rootOne => 88
  | .secondX => 92
  | .curveTwo => 96
  | .rootTwo => 99
  | .signU => 103
  | .signY => 106
  | .negY => 121

def CallSite.delta : CallSite → Int
  | .squareU => riscvSquareDelta
  | .scale => riscvMulDelta
  | .squareZ => riscvSquareDelta
  | .denom => riscvAddDelta
  | .timesA => riscvMulDelta
  | .invZA => riscvInverseDelta
  | .exceptionX => riscvMulDelta
  | .negB => riscvNegDelta
  | .invA => riscvInverseDelta
  | .ratio => riscvMulDelta
  | .invDen => riscvInverseDelta
  | .plusOne => riscvScalarDelta
  | .normalX => riscvMulDelta
  | .curveOne => riscvCurveDelta
  | .rootOne => riscvSqrtDelta
  | .secondX => riscvMulDelta
  | .curveTwo => riscvCurveDelta
  | .rootTwo => riscvSqrtDelta
  | .signU => riscvSignDelta
  | .signY => riscvSignDelta
  | .negY => riscvNegDelta

def CallSite.arguments : CallSite → List Op
  | .squareU => [address 10 18 0, address 11 2 0]
  | .scale => [address 10 19 192, address 11 2 0, address 12 2 96]
  | .squareZ => [address 10 2 96, address 11 2 192]
  | .denom => [address 10 2 192, address 11 2 96, address 12 2 288]
  | .timesA => [address 10 19 192, address 11 19 0, address 12 2 672]
  | .invZA => [address 10 2 672, address 11 2 768]
  | .exceptionX => [address 10 19 96, address 11 2 768, address 12 2 288]
  | .negB => [address 10 19 96, address 11 2 384]
  | .invA => [address 10 19 0, address 11 2 672]
  | .ratio => [address 10 2 384, address 11 2 672, address 12 2 768]
  | .invDen => [address 10 2 288, address 11 2 672]
  | .plusOne => [address 10 2 672, address 11 2 672, insn (.auipc 12 0x7000) 4, insn (.addi 12 12 (-392)) 4, insn (.addi 12 12 56) 4]
  | .normalX => [address 10 2 768, address 11 2 672, address 12 2 288]
  | .curveOne => [address 10 2 480, address 11 2 384]
  | .rootOne => [address 10 2 384, address 11 2 576]
  | .secondX => [address 10 2 96, address 11 2 288, address 12 2 480]
  | .curveTwo => [address 10 2 480, address 11 2 384]
  | .rootTwo => [address 10 2 384, address 11 2 576]
  | .signU => [address 10 18 0, address 11 2 864]
  | .signY => [address 10 2 576, address 11 2 872]
  | .negY => [address 10 2 576, address 11 9 96]

theorem argument_shapes (site : CallSite) :
    (code.drop site.index).take site.arguments.length = site.arguments ∧
      ((riscvInstructions.take site.index).map Array.size).sum = site.start ∧
      ((riscvInstructions.take (site.index + site.arguments.length)).map Array.size).sum = site.offset := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → CPU → Addr
  | .squareU => fun s => s.reg 18#5
  | .scale => fun s => s.reg 19#5 + 192
  | .squareZ => fun s => s.reg 2#5 + 96
  | .denom => fun s => s.reg 2#5 + 192
  | .timesA => fun s => s.reg 19#5 + 192
  | .invZA => fun s => s.reg 2#5 + 672
  | .exceptionX => fun s => s.reg 19#5 + 96
  | .negB => fun s => s.reg 19#5 + 96
  | .invA => fun s => s.reg 19#5
  | .ratio => fun s => s.reg 2#5 + 384
  | .invDen => fun s => s.reg 2#5 + 288
  | .plusOne => fun s => s.reg 2#5 + 672
  | .normalX => fun s => s.reg 2#5 + 768
  | .curveOne => fun s => s.reg 2#5 + 480
  | .rootOne => fun s => s.reg 2#5 + 384
  | .secondX => fun s => s.reg 2#5 + 96
  | .curveTwo => fun s => s.reg 2#5 + 480
  | .rootTwo => fun s => s.reg 2#5 + 384
  | .signU => fun s => s.reg 18#5
  | .signY => fun s => s.reg 2#5 + 576
  | .negY => fun s => s.reg 2#5 + 576

def CallSite.second : CallSite → CPU → Addr
  | .squareU => fun s => s.reg 2#5
  | .scale => fun s => s.reg 2#5
  | .squareZ => fun s => s.reg 2#5 + 192
  | .denom => fun s => s.reg 2#5 + 96
  | .timesA => fun s => s.reg 19#5
  | .invZA => fun s => s.reg 2#5 + 768
  | .exceptionX => fun s => s.reg 2#5 + 768
  | .negB => fun s => s.reg 2#5 + 384
  | .invA => fun s => s.reg 2#5 + 672
  | .ratio => fun s => s.reg 2#5 + 672
  | .invDen => fun s => s.reg 2#5 + 672
  | .plusOne => fun s => s.reg 2#5 + 672
  | .normalX => fun s => s.reg 2#5 + 672
  | .curveOne => fun s => s.reg 2#5 + 384
  | .rootOne => fun s => s.reg 2#5 + 576
  | .secondX => fun s => s.reg 2#5 + 288
  | .curveTwo => fun s => s.reg 2#5 + 384
  | .rootTwo => fun s => s.reg 2#5 + 576
  | .signU => fun s => s.reg 2#5 + 864
  | .signY => fun s => s.reg 2#5 + 872
  | .negY => fun s => s.reg 9#5 + 96

def CallSite.third : CallSite → CPU → Addr
  | .squareU => fun s => s.reg 12#5
  | .scale => fun s => s.reg 2#5 + 96
  | .squareZ => fun s => s.reg 12#5
  | .denom => fun s => s.reg 2#5 + 288
  | .timesA => fun s => s.reg 2#5 + 672
  | .invZA => fun s => s.reg 12#5
  | .exceptionX => fun s => s.reg 2#5 + 288
  | .negB => fun s => s.reg 12#5
  | .invA => fun s => s.reg 12#5
  | .ratio => fun s => s.reg 2#5 + 768
  | .invDen => fun s => s.reg 12#5
  | .plusOne => fun s => s.pc + BitVec.ofNat 64 (riscvOneDelta - 204)
  | .normalX => fun s => s.reg 2#5 + 288
  | .curveOne => fun s => s.reg 12#5
  | .rootOne => fun s => s.reg 12#5
  | .secondX => fun s => s.reg 2#5 + 480
  | .curveTwo => fun s => s.reg 12#5
  | .rootTwo => fun s => s.reg 12#5
  | .signU => fun s => s.reg 12#5
  | .signY => fun s => s.reg 12#5
  | .negY => fun s => s.reg 12#5

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  table : t.reg 19#5 = s.reg 19#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (site : CallSite) (s : CPU) :
    Prepared site s (execute site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third, CallSite.arguments,
      CallSite.offset, CallSite.start, address, move, insn, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance,
      pc_put, pc_advance, BitVec.add_assoc, riscvOneDelta]
  all_goals exact reg_zero s

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsSimpleSwu.RISCV64
