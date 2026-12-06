import Proofs.Ed25519PublicKey.ARM64PointMulImages

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt callerEnter callerLeave)

def encodeProgram := routineImage Ed25519PublicKeyImage.ARM64.point_encode
def powerProgram := routineImage Ed25519PublicKeyImage.ARM64.fe_pow
def encodeSave := callerEnter 96#12
def encodeRestore := callerLeave 96#12
def powerSave := callerEnter 64#12
def powerRestore := callerLeave 64#12
def powerStatus := Arm64.Instr.moveWide .W64 .MOVZ .x0 0#16 0

private def loadLocal (r : Arm64.Reg) (off : BitVec 12) := Arm64.Instr.addSubImm .W64 .ADD r .sp off false
private def localFrom (dst src : Arm64.Reg) (off : BitVec 12) := Arm64.Instr.addSubImm .W64 .ADD dst src off false
private def moveReg (dst src : Arm64.Reg) := Arm64.Instr.logicalShift .W64 .ORR dst .xzr src .LSL 0

def encodePowerArgs : List Arm64.Instr :=
  [moveReg .x19 .x0, moveReg .x20 .x1, localFrom .x0 .x20 64, .adr false .x1 2028#64, loadLocal .x2 0]
def encodeXArgs : List Arm64.Instr := [loadLocal .x0 32, moveReg .x1 .x20, loadLocal .x2 0]
def encodeYArgs : List Arm64.Instr := [loadLocal .x0 64, localFrom .x1 .x20 32, loadLocal .x2 0]
def encodeFreezeArgs (off : BitVec 12) : List Arm64.Instr := [loadLocal .x0 off, loadLocal .x1 off]

def encodeFinishCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 32#64),
    .ldp .W64 false .x10 .x11 (.Offset .sp 64#64), .ldp .W64 false .x12 .x13 (.Offset .sp 80#64),
    .logicalShift .W64 .ORR .x13 .x13 .x9 .LSL 63,
    .stp .W64 .x10 .x11 (.Offset .x19 0), .stp .W64 .x12 .x13 (.Offset .x19 16#64)]

def powerSetup : List Arm64.Instr :=
  [moveReg .x19 .x2, moveReg .x21 .x1,
    .ldp .W64 false .x9 .x10 (.Offset .x0 0), .ldp .W64 false .x11 .x12 (.Offset .x0 16#64),
    .stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16#64),
    .moveWide .W64 .MOVZ .x9 1#16 0, .stp .W64 .x9 .xzr (.Offset .sp 32#64),
    .stp .W64 .xzr .xzr (.Offset .sp 48#64), .moveWide .W64 .MOVZ .x20 254#16 0]

def powerSquareArgs : List Arm64.Instr := [loadLocal .x0 32, loadLocal .x1 32, loadLocal .x2 32]

def powerProbe : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x10 .x20 6 63, .ldr .W64 .X64 false .x9 (.RegOffset .x21 .x10 .UXTX 3),
    .dataProc2 .W64 .LSRV .x9 .x9 .x20, .tbz .W32 false .x9 0 20#64]

def powerProductArgs : List Arm64.Instr := [loadLocal .x0 32, loadLocal .x1 32, loadLocal .x2 0]
def powerLatch : List Arm64.Instr := [.addSubImm .W64 .SUBS .x20 .x20 1#12 false, .bCond .GE (-52#64)]
def powerOutput : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 32#64), .ldp .W64 false .x11 .x12 (.Offset .sp 48#64),
    .stp .W64 .x9 .x10 (.Offset .x19 0), .stp .W64 .x11 .x12 (.Offset .x19 16#64)]

theorem encode_decodes :
    checkStraightLine encodeProgram 0 encodeSave = true ∧
    checkStraightLine encodeProgram 32 encodePowerArgs = true ∧
    decodeAt encodeProgram 52 = some (.bl (976#64 - 52#64)) ∧
    checkStraightLine encodeProgram 56 encodeXArgs = true ∧
    decodeAt encodeProgram 68 = some (.bl (1296#64 - 68#64)) ∧
    checkStraightLine encodeProgram 72 encodeYArgs = true ∧
    decodeAt encodeProgram 84 = some (.bl (1296#64 - 84#64)) ∧
    checkStraightLine encodeProgram 88 (encodeFreezeArgs 32) = true ∧
    decodeAt encodeProgram 96 = some (.bl (1168#64 - 96#64)) ∧
    checkStraightLine encodeProgram 100 (encodeFreezeArgs 64) = true ∧
    decodeAt encodeProgram 108 = some (.bl (1168#64 - 108#64)) ∧
    checkStraightLine encodeProgram 112 encodeFinishCode = true ∧
    checkStraightLine encodeProgram 136 encodeRestore = true := by decide +kernel

theorem power_decodes :
    checkStraightLine powerProgram 0 powerSave = true ∧
    checkStraightLine powerProgram 32 powerSetup = true ∧
    checkStraightLine powerProgram 72 powerSquareArgs = true ∧
    decodeAt powerProgram 84 = some (.bl (320#64 - 84#64)) ∧
    [88, 92, 96, 100].map (decodeAt powerProgram) = powerProbe.map some ∧
    checkStraightLine powerProgram 104 powerProductArgs = true ∧
    decodeAt powerProgram 116 = some (.bl (320#64 - 116#64)) ∧
    checkStraightLine powerProgram 120 powerLatch = true ∧
    checkStraightLine powerProgram 128 powerOutput = true ∧
    checkStraightLine powerProgram 148 powerRestore = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem powerStatus_decodes : checkStraightLine powerProgram 144 [powerStatus] = true := by decide +kernel

end Crypto.Ed25519.PublicKey.ARM64
