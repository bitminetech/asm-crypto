import Models.KzgFrFromBytesImage
import Proofs.KzgFrFromDigest.ARMEntry

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def loadPrefix : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 32 false, .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0] ++
  Crypto.Kzg.FrFromDigest.ARM64.loadAndSwap

def locate : List Instr :=
  [.adr false .x15 (BitVec.ofNat 64 (arm64R2Offset - 72 - 60)),
   .ldp .W64 false .x2 .x3 (.Offset .x15 0),
   .ldp .W64 false .x4 .x5 (.Offset .x15 16)]

def compareLimbs : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x2 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x10 .x3,
   .addSubCarry .W64 .SUBS .xzr .x11 .x4,
   .addSubCarry .W64 .SUBS .xzr .x12 .x5]

def beforeTest : List Instr := loadPrefix ++ locate ++ compareLimbs

def test : Instr := .bCond .CS (BitVec.ofNat 64 (arm64RejectOffset - arm64CompareOffset))

def validSetup : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16),
   .logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0, .addSubImm .W64 .ADD .x1 .sp 0 false,
   .addSubImm .W64 .ADD .x2 .x15 72 false]

def call : Instr := .bl (BitVec.ofInt 64 (arm64FrMulDelta - arm64CallOffset))

def tail (status : BitVec 16) : List Instr := .moveWide .W64 .MOVZ .x0 status 0 ::
  .addSubImm .W64 .ADD .sp .sp 32 false :: restoreCode 96

def program : List Instr := beforeTest ++ [test] ++ validSetup ++ [call] ++ tail 0 ++ tail 10

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrFromBytes.ARM64
