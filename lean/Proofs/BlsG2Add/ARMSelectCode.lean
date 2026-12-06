import Proofs.BlsG2Add.ARMCode

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (Instr Reg)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt)
open Crypto.HMACSHA256.ARM64 (restoreCode)

def comparePair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
   .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]

def compareSetup (left right : BitVec 12) : List Instr :=
  [addImm .x13 .sp left,addImm .x14 .sp right,.moveWide .W64 .MOVZ .x15 0 0]

def compareWords (left right : BitVec 12) : List Instr :=
  compareSetup left right ++ (List.replicate 6 comparePair).flatten

def flagMask (r : Reg) : Instr := .condSelect .W64 .CSINV r .xzr .xzr .NE

def comparison (left right : BitVec 12) (dest : Reg) : List Instr :=
  compareWords left right ++ [.addSubImm .W64 .SUBS .xzr .x15 0 false,flagMask dest]

def zeroWords (src : Reg) : List Instr :=
  [addImm .x12 src 192,.moveWide .W64 .MOVZ .x9 0 0] ++
    (List.replicate 6 BlsG2Double.ARM64.testPair).flatten

def identity (src dest : Reg) : List Instr :=
  zeroWords src ++ [.addSubImm .W64 .SUBS .xzr .x9 0 false, flagMask dest]

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def fillOneArguments (pc : Nat) (offset : BitVec 12) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64MontgomeryOneDelta - 56 - pc)),
    addImm .x11 .x11 56,addImm .x12 .x26 offset]

def fillOne (pc : Nat) (offset : BitVec 12) : List Instr :=
  fillOneArguments pc offset ++ (List.replicate 3 copyPair).flatten

def zeroPairs (offset : BitVec 12) (pairs : Nat) : List Instr :=
  addImm .x12 .x26 offset :: List.replicate pairs (.stp .W64 .xzr .xzr (.PostIndex .x12 16))

def selectArgs : List Instr :=
  [.logicalShift .W64 .ORN .x22 .xzr .x22 .LSL 0,addImm .x26 .sp 288] ++
    fillOne 1012 0 ++ zeroPairs 48 3 ++ fillOne 1064 96 ++ zeroPairs 144 9 ++
    [addImm .x27 .sp 768,.moveWide .W64 .MOVZ .x13 0 0]

def indexed (base : Reg) : Arm64.AddrMode := .RegOffset base .x13 .UXTX 0

def selectWith (base choose : Reg) : List Instr :=
  [.ldr .W64 .X64 false .x10 (indexed base),
   .logicalShift .W64 .EOR .x10 .x10 .x9 .LSL 0,
   .logicalShift .W64 .AND .x10 .x10 choose .LSL 0,
   .logicalShift .W64 .EOR .x9 .x9 .x10 .LSL 0]

def selectCycle : List Instr :=
  [.ldr .W64 .X64 false .x9 (indexed .x26)] ++
    selectWith .sp .x23 ++ selectWith .x27 .x22 ++ selectWith .x19 .x25 ++ selectWith .x20 .x24 ++
    [.str .X64 .x9 (indexed .x21),addImm .x13 .x13 8,
      .addSubImm .W64 .SUBS .xzr .x13 288 false]

def loopBack : Instr := .bCond .NE (-80#64)

def release : List Instr := [.moveWide .W64 .MOVZ .x0 0 0,addImm .sp .sp 1056] ++ restoreCode 96

theorem selector_replay_sites :
    checkStraightLine program 164 (comparison 192 288 .x22 ++ comparison 384 480 .x23) = true ∧
    checkStraightLine program 828 (identity .x19 .x24 ++ identity .x20 .x25) = true ∧
    checkStraightLine program 1004 selectArgs = true ∧
    checkStraightLine program 1148 (selectCycle ++ [loopBack]) = true ∧
    checkStraightLine program 1232 release = true := by decide +kernel

end Crypto.BlsG2Add.ARM64
