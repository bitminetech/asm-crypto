import Models.BlsFpToBytesStandardImage
import Proofs.BlsFpCanonical.ARMStandardCode

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (Instr)
open Crypto.BlsFpToBytes.Standard
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def beforeCall : List Instr := saveCode 96#64 ++
  [.addSubImm .W64 .SUB .sp .sp 48 false,
   .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 0 false]

def call : Instr := .bl (BitVec.ofInt 64 (arm64CanonicalDelta - arm64CallOffset))

def encodeCode : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 0),
   .ldp .W64 false .x11 .x12 (.Offset .sp 16),
   .ldp .W64 false .x13 .x14 (.Offset .sp 32),
   .dataProc1 .W64 .REV .x9 .x9,
   .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11,
   .dataProc1 .W64 .REV .x12 .x12,
   .dataProc1 .W64 .REV .x13 .x13,
   .dataProc1 .W64 .REV .x14 .x14,
   .stp .W64 .x14 .x13 (.Offset .x19 0),
   .stp .W64 .x12 .x11 (.Offset .x19 16),
   .stp .W64 .x10 .x9 (.Offset .x19 32)]

def restore : List Instr := .addSubImm .W64 .ADD .sp .sp 48 false :: restoreCode 96#64
def afterCall : List Instr := encodeCode ++ restore
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : beforeCall.length * 4 = arm64CallOffset := by decide +kernel

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpToBytes.ARM64.StandardCall
