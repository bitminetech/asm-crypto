import Proofs.BlsHashToG2.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsHashToG2.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

inductive CallSite where
  | point | affine | x0 | x1 | y0 | y1

def CallSite.offset : CallSite → Nat
  | .point => 96
  | .affine => 200
  | .x0 => 212
  | .x1 => 224
  | .y0 => 236
  | .y1 => 248

def CallSite.start : CallSite → Nat
  | .point => 76
  | .affine => 192
  | .x0 => 204
  | .x1 => 216
  | .y0 => 228
  | .y1 => 240

def CallSite.delta : CallSite → Int
  | .point => arm64PointDelta
  | .affine => arm64AffineDelta
  | .x0 => arm64EncodeDelta
  | .x1 => arm64EncodeDelta
  | .y0 => arm64EncodeDelta
  | .y1 => arm64EncodeDelta

def CallSite.arguments : CallSite → List Instr
  | .point => [addImm .x23 .x21 8, move .x0 .x19, move .x1 .x20,
      move .x2 .x23, addImm .x3 .x23 1416]
  | .affine => [addImm .x0 .x23 1416, addImm .x1 .sp 0]
  | .x0 => [addImm .x0 .sp 0, addImm .x1 .x22 0]
  | .x1 => [addImm .x0 .sp 48, addImm .x1 .x22 48]
  | .y0 => [addImm .x0 .sp 96, addImm .x1 .x22 96]
  | .y1 => [addImm .x0 .sp 144, addImm .x1 .x22 144]

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .point => fun s => s.readReg64 .x19
  | .affine => fun s => s.readReg64 .x23 + 1416
  | .x0 => fun s => s.sp + 0
  | .x1 => fun s => s.sp + 48
  | .y0 => fun s => s.sp + 96
  | .y1 => fun s => s.sp + 144

def CallSite.second : CallSite → State → Address
  | .point => fun s => s.readReg64 .x20
  | .affine => fun s => s.sp
  | .x0 => fun s => s.readReg64 .x22 + 0
  | .x1 => fun s => s.readReg64 .x22 + 48
  | .y0 => fun s => s.readReg64 .x22 + 96
  | .y1 => fun s => s.readReg64 .x22 + 144

def CallSite.third : CallSite → State → Address
  | .point => fun s => s.readReg64 .x21 + 8
  | .affine => fun s => s.readReg64 .x2
  | .x0 => fun s => s.readReg64 .x2
  | .x1 => fun s => s.readReg64 .x2
  | .y0 => fun s => s.readReg64 .x2
  | .y1 => fun s => s.readReg64 .x2

def CallSite.fourth : CallSite → State → Address
  | .point => fun s => s.readReg64 .x21 + 8 + 1416
  | .affine => fun s => s.readReg64 .x3
  | .x0 => fun s => s.readReg64 .x3
  | .x1 => fun s => s.readReg64 .x3
  | .y0 => fun s => s.readReg64 .x3
  | .y1 => fun s => s.readReg64 .x3

def CallSite.slot : CallSite → State → Address
  | .point => fun s => s.readReg64 .x21 + 8
  | .affine => fun s => s.readReg64 .x23
  | .x0 => fun s => s.readReg64 .x23
  | .x1 => fun s => s.readReg64 .x23
  | .y0 => fun s => s.readReg64 .x23
  | .y1 => fun s => s.readReg64 .x23

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  fourth : t.readReg64 .x3 = site.fourth s
  slot : t.readReg64 .x23 = site.slot s
  point : t.readReg64 .x22 = s.readReg64 .x22
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem prepare_effect (site : CallSite) (s : State) :
    Prepared site s (runDecoded site.arguments s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [CallSite.arguments, CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.slot, CallSite.offset, CallSite.start,
      move, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms call_sites
#print axioms prepare_effect

end Crypto.BlsHashToG2.ARM64
