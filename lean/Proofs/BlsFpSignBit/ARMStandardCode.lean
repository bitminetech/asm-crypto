import Models.BlsFpSignBitStandardImage
import Proofs.BlsFpNeg.ARM64Code
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (Instr)
open Crypto.BlsFpSignBit.Standard
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.BlsFpNeg.ARM64 (difference loadConstants)

def beforeCall : List Instr := saveCode 96#64 ++
  [.addSubImm .W64 .SUB .sp .sp 48 false,
   .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 0 false]

def call : Instr := .bl (BitVec.ofInt 64 (arm64CanonicalDelta - arm64CallOffset))

def loadInput : List Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .sp 0),
   .ldp .W64 false .x5 .x6 (.Offset .sp 16),
   .ldp .W64 false .x7 .x8 (.Offset .sp 32)]

def locateModulus : Instr := .adr false .x16 (BitVec.ofInt 64 (arm64ModulusDelta - 56))

def compare : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x3 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x10 .x4,
   .addSubCarry .W64 .SUBS .xzr .x11 .x5,
   .addSubCarry .W64 .SUBS .xzr .x12 .x6,
   .addSubCarry .W64 .SUBS .xzr .x13 .x7,
   .addSubCarry .W64 .SUBS .xzr .x14 .x8]

def readBorrow : Instr := .condSelect .W64 .CSINC .x9 .xzr .xzr .CS
def emit : Instr := .str .X64 .x9 (.Offset .x19 0)

def body : List Instr :=
  loadInput ++ [locateModulus] ++ loadConstants ++ difference ++ compare ++ [readBorrow, emit]

def restore : List Instr := .moveWide .W64 .MOVZ .x0 0 0 :: .addSubImm .W64 .ADD .sp .sp 48 false :: restoreCode 96#64
def program : List Instr := beforeCall ++ [call] ++ body ++ restore

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpSignBit.ARM64.StandardCall
