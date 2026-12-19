import Proofs.BlsSign.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsSign.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

inductive CallSite where
  | secret | point | mul | compress

def CallSite.offset : CallSite → Nat
  | .secret => 56
  | .point => 108
  | .mul => 128
  | .compress => 140

def CallSite.start : CallSite → Nat
  | .secret => 48
  | .point => 88
  | .mul => 116
  | .compress => 132

def CallSite.delta : CallSite → Int
  | .secret => arm64SecretDelta
  | .point => arm64PointDelta
  | .mul => arm64MulDelta
  | .compress => arm64CompressDelta

def CallSite.arguments : CallSite → List Instr
  | .secret => [move .x0 .x19, addImm .x1 .sp 0]
  | .point => [addImm .x23 .x21 8, move .x0 .x20, .adr false .x1 34104#64,
      addImm .x2 .x23 288, move .x3 .x23]
  | .mul => [move .x0 .x23, addImm .x1 .sp 0, addImm .x2 .x23 288]
  | .compress => [addImm .x0 .x23 288, addImm .x1 .x22 0]

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .secret => fun s => s.readReg64 .x19
  | .point => fun s => s.readReg64 .x20
  | .mul => fun s => s.readReg64 .x23
  | .compress => fun s => s.readReg64 .x23 + 288

def CallSite.second : CallSite → State → Address
  | .secret => fun s => s.sp
  | .point => fun s => s.pc + 34112
  | .mul => fun s => s.sp
  | .compress => fun s => s.readReg64 .x22

def CallSite.third : CallSite → State → Address
  | .secret => fun s => s.readReg64 .x2
  | .point => fun s => s.readReg64 .x21 + 8 + 288
  | .mul => fun s => s.readReg64 .x23 + 288
  | .compress => fun s => s.readReg64 .x2

def CallSite.fourth : CallSite → State → Address
  | .secret => fun s => s.readReg64 .x3
  | .point => fun s => s.readReg64 .x21 + 8
  | .mul => fun s => s.readReg64 .x3
  | .compress => fun s => s.readReg64 .x3

def CallSite.slot : CallSite → State → Address
  | .secret => fun s => s.readReg64 .x23
  | .point => fun s => s.readReg64 .x21 + 8
  | .mul => fun s => s.readReg64 .x23
  | .compress => fun s => s.readReg64 .x23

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

end Crypto.BlsSign.ARM64
