import Proofs.BlsCoreVerify.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsCoreVerify.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

open Crypto.BlsCoreVerify.Image

inductive CallSite where
  | parse | group | validate | negate | hash | pair

def CallSite.offset : CallSite → Nat
  | .parse => 64
  | .group => 80
  | .validate => 100
  | .negate => 116
  | .hash => 136
  | .pair => 260

def CallSite.start : CallSite → Nat
  | .parse => 56
  | .group => 72
  | .validate => 92
  | .negate => 108
  | .hash => 120
  | .pair => 248

def CallSite.delta : CallSite → Int
  | .parse => arm64UncompressDelta
  | .group => arm64SubgroupDelta
  | .validate => arm64ValidateDelta
  | .negate => arm64NegDelta
  | .hash => arm64HashDelta
  | .pair => arm64PairingDelta

def CallSite.arguments : CallSite → List Instr
  | .parse => [move .x0 .x21, addImm .x1 .x22 152]
  | .group => [addImm .x0 .x22 152, addImm .x1 .sp 0]
  | .validate => [move .x0 .x19, addImm .x1 .x22 584]
  | .negate => [addImm .x0 .x22 584, addImm .x1 .x22 440]
  | .hash => [move .x0 .x20, .adr false .x1 22716#64, addImm .x2 .x22 880, addImm .x3 .x22 584]
  | .pair => [move .x0 .x22, addImm .x1 .x22 880, move .x2 .x23]

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .parse => fun s => s.readReg64 .x21
  | .group => fun s => s.readReg64 .x22 + 152
  | .validate => fun s => s.readReg64 .x19
  | .negate => fun s => s.readReg64 .x22 + 584
  | .hash => fun s => s.readReg64 .x20
  | .pair => fun s => s.readReg64 .x22

def CallSite.second : CallSite → State → Address
  | .parse => fun s => s.readReg64 .x22 + 152
  | .group => fun s => s.sp
  | .validate => fun s => s.readReg64 .x22 + 584
  | .negate => fun s => s.readReg64 .x22 + 440
  | .hash => fun s => s.pc + 22720
  | .pair => fun s => s.readReg64 .x22 + 880

def CallSite.third : CallSite → State → Address
  | .parse => fun s => s.readReg64 .x2
  | .group => fun s => s.readReg64 .x2
  | .validate => fun s => s.readReg64 .x2
  | .negate => fun s => s.readReg64 .x2
  | .hash => fun s => s.readReg64 .x22 + 880
  | .pair => fun s => s.readReg64 .x23

def CallSite.fourth : CallSite → State → Address
  | .parse => fun s => s.readReg64 .x3
  | .group => fun s => s.readReg64 .x3
  | .validate => fun s => s.readReg64 .x3
  | .negate => fun s => s.readReg64 .x3
  | .hash => fun s => s.readReg64 .x22 + 584
  | .pair => fun s => s.readReg64 .x3

def CallSite.slot (_site : CallSite) (s : State) : Address := s.readReg64 .x23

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

end Crypto.BlsCoreVerify.ARM64
