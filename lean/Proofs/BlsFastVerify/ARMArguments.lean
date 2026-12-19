import Proofs.BlsFastVerify.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFastVerify.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

open Crypto.BlsFastVerify.Image

inductive CallSite where
  | aggregate | compress | core

def CallSite.offset : CallSite → Nat
  | .aggregate => 68
  | .compress => 84
  | .core => 108

def CallSite.start : CallSite → Nat
  | .aggregate => 56
  | .compress => 76
  | .core => 88

def CallSite.delta : CallSite → Int
  | .aggregate => arm64AggregateDelta
  | .compress => arm64CompressDelta
  | .core => arm64CoreDelta

def CallSite.arguments : CallSite → List Instr
  | .aggregate => aggregateArgs
  | .compress => compressArgs
  | .core => coreArgs

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .aggregate => fun s => s.readReg64 .x19
  | .compress => fun s => s.readReg64 .x24
  | .core => fun s => s.readReg64 .x24 + 144#64

def CallSite.second : CallSite → State → Address
  | .aggregate => fun s => s.sp
  | .compress => fun s => s.readReg64 .x24 + 144#64
  | .core => fun s => s.readReg64 .x20

def CallSite.third : CallSite → State → Address
  | .aggregate => fun s => s.readReg64 .x2
  | .compress => fun s => s.readReg64 .x2
  | .core => fun s => s.readReg64 .x21

def CallSite.fourth : CallSite → State → Address
  | .aggregate => fun s => s.readReg64 .x3
  | .compress => fun s => s.readReg64 .x3
  | .core => fun s => s.readReg64 .x22

def CallSite.fifth : CallSite → State → Address
  | .aggregate => fun s => s.readReg64 .x4
  | .compress => fun s => s.readReg64 .x4
  | .core => fun s => s.readReg64 .x23

def CallSite.temp : CallSite → State → Address
  | .aggregate => fun s => s.sp
  | .compress => fun s => s.readReg64 .x24
  | .core => fun s => s.readReg64 .x24

def CallSite.slot (_site : CallSite) (s : State) : Address := s.readReg64 .x23

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  fourth : t.readReg64 .x3 = site.fourth s
  fifth : t.readReg64 .x4 = site.fifth s
  temp : t.readReg64 .x24 = site.temp s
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
    simp (config := {decide := true}) [CallSite.arguments, aggregateArgs, compressArgs, coreArgs, CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.fifth, CallSite.temp, CallSite.slot, CallSite.offset, CallSite.start,
      move, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms call_sites
#print axioms prepare_effect

end Crypto.BlsFastVerify.ARM64
