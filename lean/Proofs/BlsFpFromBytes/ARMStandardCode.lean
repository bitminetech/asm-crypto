import Models.BlsFpFromBytesStandardImage
import Proofs.BlsFpCanonical.ARMCode

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (Instr)
open Crypto.BlsFpFromBytes.Standard
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def loadAndSwap : List Instr :=
  [.ldp .W64 false .x14 .x13 (.Offset .x0 0),
   .ldp .W64 false .x12 .x11 (.Offset .x0 16),
   .ldp .W64 false .x10 .x9 (.Offset .x0 32),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12,
   .dataProc1 .W64 .REV .x13 .x13, .dataProc1 .W64 .REV .x14 .x14]

def loadPrefix : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 48 false, .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0] ++ loadAndSwap

def locate : List Instr :=
  [.adr false .x15 (BitVec.ofNat 64 (arm64PoolDelta - 72)),
   .ldp .W64 false .x2 .x3 (.Offset .x15 0),
   .ldp .W64 false .x4 .x5 (.Offset .x15 16),
   .ldp .W64 false .x6 .x7 (.Offset .x15 32)]

def compareLimbs : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x2 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x10 .x3,
   .addSubCarry .W64 .SUBS .xzr .x11 .x4,
   .addSubCarry .W64 .SUBS .xzr .x12 .x5,
   .addSubCarry .W64 .SUBS .xzr .x13 .x6,
   .addSubCarry .W64 .SUBS .xzr .x14 .x7]

def beforeTest : List Instr := loadPrefix ++ locate ++ compareLimbs

def testOffset : Nat := 112
def rejectOffset : Nat := 180

def test : Instr := .bCond .CS (BitVec.ofNat 64 (rejectOffset - testOffset))

def validSetup : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16),
   .stp .W64 .x13 .x14 (.Offset .sp 32), .addSubImm .W64 .ADD .x0 .sp 0 false,
   .addSubImm .W64 .ADD .x1 .x15 104 false, .logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0]

def call : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - arm64CallOffset))

def tail (status : BitVec 16) : List Instr := .moveWide .W64 .MOVZ .x0 status 0 ::
  .addSubImm .W64 .ADD .sp .sp 48 false :: restoreCode 96

def program : List Instr := beforeTest ++ [test] ++ validSetup ++ [call] ++ tail 0 ++ tail 10

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpFromBytes.StandardARM64
