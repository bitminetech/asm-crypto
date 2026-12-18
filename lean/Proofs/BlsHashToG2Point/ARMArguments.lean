import Proofs.BlsHashToG2Point.ARMCode
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsHashToG2Point.ARM64

open Arm64 (State Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

abbrev Address := BitVec 64

inductive CallSite where
  | xmd | field0 | field1 | field2 | field3
  | swu0 | swu1 | iso0 | iso1 | add | clear

def CallSite.offset : CallSite → Nat
  | .xmd => 76
  | .field0 => 88
  | .field1 => 100
  | .field2 => 112
  | .field3 => 124
  | .swu0 => 136
  | .swu1 => 152
  | .iso0 => 168
  | .iso1 => 180
  | .add => 196
  | .clear => 212

def CallSite.start : CallSite → Nat
  | .xmd => 76
  | .field0 => 80
  | .field1 => 92
  | .field2 => 104
  | .field3 => 116
  | .swu0 => 128
  | .swu1 => 144
  | .iso0 => 160
  | .iso1 => 172
  | .add => 184
  | .clear => 200

def CallSite.delta : CallSite → Int
  | .xmd => arm64XmdDelta
  | .field0 => arm64FieldDelta
  | .field1 => arm64FieldDelta
  | .field2 => arm64FieldDelta
  | .field3 => arm64FieldDelta
  | .swu0 => arm64SwuDelta
  | .swu1 => arm64SwuDelta
  | .iso0 => arm64IsoDelta
  | .iso1 => arm64IsoDelta
  | .add => arm64AddDelta
  | .clear => arm64ClearDelta

def CallSite.arguments : CallSite → List Instr
  | .xmd => []
  | .field0 => [addImm .x0 .x21 32, addImm .x1 .x21 1704]
  | .field1 => [addImm .x0 .x21 96, addImm .x1 .x21 1752]
  | .field2 => [addImm .x0 .x21 160, addImm .x1 .x21 352]
  | .field3 => [addImm .x0 .x21 224, addImm .x1 .x21 400]
  | .swu0 => [addImm .x0 .x21 448, addImm .x1 .x21 1704]
  | .swu1 => [addImm .x0 .x21 640, addImm .x1 .x21 352]
  | .iso0 => [addImm .x0 .x21 448, addImm .x1 .x21 832]
  | .iso1 => [addImm .x0 .x21 640, addImm .x1 .x21 1120]
  | .add => [addImm .x0 .x21 832, addImm .x1 .x21 1120, addImm .x2 .x21 448]
  | .clear => [addImm .x0 .x21 448, addImm .x1 .x21 1704, addImm .x2 .x22 0]

def CallSite.branch (site : CallSite) : Instr := .bl (BitVec.ofInt 64 (site.delta - site.offset))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem call_sites (site : CallSite) :
    checkStraightLine (routineImage arm64Instructions) site.start site.arguments = true ∧
      decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

def CallSite.first : CallSite → State → Address
  | .xmd => fun s => s.readReg64 .x0
  | .field0 => fun s => s.readReg64 .x21 + 32
  | .field1 => fun s => s.readReg64 .x21 + 96
  | .field2 => fun s => s.readReg64 .x21 + 160
  | .field3 => fun s => s.readReg64 .x21 + 224
  | .swu0 => fun s => s.readReg64 .x21 + 448
  | .swu1 => fun s => s.readReg64 .x21 + 640
  | .iso0 => fun s => s.readReg64 .x21 + 448
  | .iso1 => fun s => s.readReg64 .x21 + 640
  | .add => fun s => s.readReg64 .x21 + 832
  | .clear => fun s => s.readReg64 .x21 + 448

def CallSite.second : CallSite → State → Address
  | .xmd => fun s => s.readReg64 .x1
  | .field0 => fun s => s.readReg64 .x21 + 1704
  | .field1 => fun s => s.readReg64 .x21 + 1752
  | .field2 => fun s => s.readReg64 .x21 + 352
  | .field3 => fun s => s.readReg64 .x21 + 400
  | .swu0 => fun s => s.readReg64 .x21 + 1704
  | .swu1 => fun s => s.readReg64 .x21 + 352
  | .iso0 => fun s => s.readReg64 .x21 + 832
  | .iso1 => fun s => s.readReg64 .x21 + 1120
  | .add => fun s => s.readReg64 .x21 + 1120
  | .clear => fun s => s.readReg64 .x21 + 1704

def CallSite.third : CallSite → State → Address
  | .xmd => fun s => s.readReg64 .x2
  | .field0 => fun s => s.readReg64 .x2
  | .field1 => fun s => s.readReg64 .x2
  | .field2 => fun s => s.readReg64 .x2
  | .field3 => fun s => s.readReg64 .x2
  | .swu0 => fun s => s.readReg64 .x2
  | .swu1 => fun s => s.readReg64 .x2
  | .iso0 => fun s => s.readReg64 .x2
  | .iso1 => fun s => s.readReg64 .x2
  | .add => fun s => s.readReg64 .x21 + 448
  | .clear => fun s => s.readReg64 .x22

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  work : t.readReg64 .x21 = s.readReg64 .x21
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
    simp (config := {decide := true}) [CallSite.arguments, CallSite.first, CallSite.second, CallSite.third, CallSite.offset, CallSite.start,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms call_sites
#print axioms prepare_effect

end Crypto.BlsHashToG2Point.ARM64
