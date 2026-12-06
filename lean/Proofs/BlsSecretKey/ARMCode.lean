import Models.BlsSecretKeyImage
import Proofs.KzgFrFromBytes.ARMCompare

namespace Crypto.BlsSecretKey.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)

def loadKey : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset .x0 0),
   .ldp .W64 false .x10 .x9 (.Offset .x0 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

def combine : List Instr :=
  [.logicalShift .W64 .ORR .x13 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x14 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x17 .x13 .x14 .LSL 0]

def loadModulus : List Instr :=
  [.adr false .x15 (BitVec.ofInt 64 (modulusOffset - 0x24)),
   .ldp .W64 false .x13 .x14 (.Offset .x15 0),
   .ldp .W64 false .x15 .x16 (.Offset .x15 16)]

def compare : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x13 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x10 .x14,
   .addSubCarry .W64 .SUBS .xzr .x11 .x15,
   .addSubCarry .W64 .SUBS .xzr .x12 .x16]

def select : List Instr := [.condSelect .W64 .CSEL .x17 .x17 .xzr .CC]

def failIfZero : Instr := .cbz .W64 false .x17 0x14#64

def success : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x1 0), .stp .W64 .x11 .x12 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def failure : List Instr := [.moveWide .W64 .MOVZ .x0 4 0, .ret .lr]

def program : List Instr := loadKey ++ combine ++ loadModulus ++ compare ++ select ++ [failIfZero] ++ success ++ failure

theorem program_decodes : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by decide +kernel

end Crypto.BlsSecretKey.ARM64
