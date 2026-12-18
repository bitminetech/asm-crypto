import Proofs.BlsSimpleSwu.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

inductive CallSite where
  | squareU | scale | squareZ | denom | timesA
  | invZA | exceptionX | negB | invA | ratio
  | invDen | plusOne | normalX | curveOne | rootOne
  | secondX | curveTwo | rootTwo | signU | signY
  | negY

def CallSite.offset : CallSite → Nat
  | .squareU => 52
  | .scale => 68
  | .squareZ => 80
  | .denom => 96
  | .timesA => 200
  | .invZA => 212
  | .exceptionX => 228
  | .negB => 244
  | .invA => 256
  | .ratio => 272
  | .invDen => 284
  | .plusOne => 308
  | .normalX => 324
  | .curveOne => 392
  | .rootOne => 404
  | .secondX => 424
  | .curveTwo => 436
  | .rootTwo => 448
  | .signU => 464
  | .signY => 476
  | .negY => 608

def CallSite.start : CallSite → Nat
  | .squareU => 44
  | .scale => 56
  | .squareZ => 72
  | .denom => 84
  | .timesA => 188
  | .invZA => 204
  | .exceptionX => 216
  | .negB => 236
  | .invA => 248
  | .ratio => 260
  | .invDen => 276
  | .plusOne => 288
  | .normalX => 312
  | .curveOne => 384
  | .rootOne => 396
  | .secondX => 412
  | .curveTwo => 428
  | .rootTwo => 440
  | .signU => 456
  | .signY => 468
  | .negY => 600

def CallSite.delta : CallSite → Int
  | .squareU => arm64SquareDelta
  | .scale => arm64MulDelta
  | .squareZ => arm64SquareDelta
  | .denom => arm64AddDelta
  | .timesA => arm64MulDelta
  | .invZA => arm64InverseDelta
  | .exceptionX => arm64MulDelta
  | .negB => arm64NegDelta
  | .invA => arm64InverseDelta
  | .ratio => arm64MulDelta
  | .invDen => arm64InverseDelta
  | .plusOne => arm64ScalarDelta
  | .normalX => arm64MulDelta
  | .curveOne => arm64CurveDelta
  | .rootOne => arm64SqrtDelta
  | .secondX => arm64MulDelta
  | .curveTwo => arm64CurveDelta
  | .rootTwo => arm64SqrtDelta
  | .signU => arm64SignDelta
  | .signY => arm64SignDelta
  | .negY => arm64NegDelta

def CallSite.arguments : CallSite → List Instr
  | .squareU => [addImm .x0 .x20 0, addImm .x1 .sp 0]
  | .scale => [addImm .x0 .x21 192, addImm .x1 .sp 0, addImm .x2 .sp 96]
  | .squareZ => [addImm .x0 .sp 96, addImm .x1 .sp 192]
  | .denom => [addImm .x0 .sp 192, addImm .x1 .sp 96, addImm .x2 .sp 288]
  | .timesA => [addImm .x0 .x21 192, addImm .x1 .x21 0, addImm .x2 .sp 672]
  | .invZA => [addImm .x0 .sp 672, addImm .x1 .sp 768]
  | .exceptionX => [addImm .x0 .x21 96, addImm .x1 .sp 768, addImm .x2 .sp 288]
  | .negB => [addImm .x0 .x21 96, addImm .x1 .sp 384]
  | .invA => [addImm .x0 .x21 0, addImm .x1 .sp 672]
  | .ratio => [addImm .x0 .sp 384, addImm .x1 .sp 672, addImm .x2 .sp 768]
  | .invDen => [addImm .x0 .sp 288, addImm .x1 .sp 672]
  | .plusOne => [.adr false .x9 (BitVec.ofNat 64 (arm64OneDelta - 56 - 288)), addImm .x9 .x9 56, addImm .x0 .sp 672, addImm .x1 .sp 672, move .x2 .x9]
  | .normalX => [addImm .x0 .sp 768, addImm .x1 .sp 672, addImm .x2 .sp 288]
  | .curveOne => [addImm .x0 .sp 480, addImm .x1 .sp 384]
  | .rootOne => [addImm .x0 .sp 384, addImm .x1 .sp 576]
  | .secondX => [addImm .x0 .sp 96, addImm .x1 .sp 288, addImm .x2 .sp 480]
  | .curveTwo => [addImm .x0 .sp 480, addImm .x1 .sp 384]
  | .rootTwo => [addImm .x0 .sp 384, addImm .x1 .sp 576]
  | .signU => [addImm .x0 .x20 0, addImm .x1 .sp 864]
  | .signY => [addImm .x0 .sp 576, addImm .x1 .sp 872]
  | .negY => [addImm .x0 .sp 576, addImm .x1 .x19 96]

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .squareU => fun s => s.readReg64 .x20
  | .scale => fun s => s.readReg64 .x21 + 192
  | .squareZ => fun s => s.sp + 96
  | .denom => fun s => s.sp + 192
  | .timesA => fun s => s.readReg64 .x21 + 192
  | .invZA => fun s => s.sp + 672
  | .exceptionX => fun s => s.readReg64 .x21 + 96
  | .negB => fun s => s.readReg64 .x21 + 96
  | .invA => fun s => s.readReg64 .x21
  | .ratio => fun s => s.sp + 384
  | .invDen => fun s => s.sp + 288
  | .plusOne => fun s => s.sp + 672
  | .normalX => fun s => s.sp + 768
  | .curveOne => fun s => s.sp + 480
  | .rootOne => fun s => s.sp + 384
  | .secondX => fun s => s.sp + 96
  | .curveTwo => fun s => s.sp + 480
  | .rootTwo => fun s => s.sp + 384
  | .signU => fun s => s.readReg64 .x20
  | .signY => fun s => s.sp + 576
  | .negY => fun s => s.sp + 576

def CallSite.second : CallSite → State → Address
  | .squareU => fun s => s.sp
  | .scale => fun s => s.sp
  | .squareZ => fun s => s.sp + 192
  | .denom => fun s => s.sp + 96
  | .timesA => fun s => s.readReg64 .x21
  | .invZA => fun s => s.sp + 768
  | .exceptionX => fun s => s.sp + 768
  | .negB => fun s => s.sp + 384
  | .invA => fun s => s.sp + 672
  | .ratio => fun s => s.sp + 672
  | .invDen => fun s => s.sp + 672
  | .plusOne => fun s => s.sp + 672
  | .normalX => fun s => s.sp + 672
  | .curveOne => fun s => s.sp + 384
  | .rootOne => fun s => s.sp + 576
  | .secondX => fun s => s.sp + 288
  | .curveTwo => fun s => s.sp + 384
  | .rootTwo => fun s => s.sp + 576
  | .signU => fun s => s.sp + 864
  | .signY => fun s => s.sp + 872
  | .negY => fun s => s.readReg64 .x19 + 96

def CallSite.third : CallSite → State → Address
  | .squareU => fun s => s.readReg64 .x2
  | .scale => fun s => s.sp + 96
  | .squareZ => fun s => s.readReg64 .x2
  | .denom => fun s => s.sp + 288
  | .timesA => fun s => s.sp + 672
  | .invZA => fun s => s.readReg64 .x2
  | .exceptionX => fun s => s.sp + 288
  | .negB => fun s => s.readReg64 .x2
  | .invA => fun s => s.readReg64 .x2
  | .ratio => fun s => s.sp + 768
  | .invDen => fun s => s.readReg64 .x2
  | .plusOne => fun s => s.pc + BitVec.ofNat 64 (arm64OneDelta - 56 - 288) + 56
  | .normalX => fun s => s.sp + 288
  | .curveOne => fun s => s.readReg64 .x2
  | .rootOne => fun s => s.readReg64 .x2
  | .secondX => fun s => s.sp + 480
  | .curveTwo => fun s => s.readReg64 .x2
  | .rootTwo => fun s => s.readReg64 .x2
  | .signU => fun s => s.readReg64 .x2
  | .signY => fun s => s.readReg64 .x2
  | .negY => fun s => s.readReg64 .x2

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  output : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x20 = s.readReg64 .x20
  table : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem prepare_effect (site : CallSite) (s : State) :
    Prepared site s (runDecoded site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.arguments, move, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      CallSite.first, CallSite.second, CallSite.third, CallSite.offset, CallSite.start,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms call_sites
#print axioms prepare_effect

end Crypto.BlsSimpleSwu.ARM64
