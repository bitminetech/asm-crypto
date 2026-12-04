import Models.KzgFrToBytesImage
import Proofs.KzgFrCanonical.ARMCode

namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def beforeCall : List Instr := saveCode 96#64 ++
  [.addSubImm .W64 .SUB .sp .sp 32 false,
   .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 0 false]

def call : Instr := .bl (BitVec.ofInt 64 (arm64CanonicalDelta - arm64CallOffset))

def encodeCode : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 0),
   .ldp .W64 false .x11 .x12 (.Offset .sp 16),
   .dataProc1 .W64 .REV .x9 .x9,
   .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11,
   .dataProc1 .W64 .REV .x12 .x12,
   .stp .W64 .x12 .x11 (.Offset .x19 0),
   .stp .W64 .x10 .x9 (.Offset .x19 16)]

def restore : List Instr := .addSubImm .W64 .ADD .sp .sp 32 false :: restoreCode 96#64
def afterCall : List Instr := encodeCode ++ restore
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : beforeCall.length * 4 = arm64CallOffset := by decide +kernel

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrToBytes.ARM64
