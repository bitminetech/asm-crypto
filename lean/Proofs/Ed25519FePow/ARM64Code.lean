import Models.Ed25519FePowImage
import Models.Ed25519PublicKeyImage
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Poly1305.ARM64Replay

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt callerEnter callerLeave)

def powerProgram := routineImage instructions
def multiplyProgram := routineImage multiplierInstructions
def powerSave := callerEnter 64#12
def powerRestore := callerLeave 64#12

private def loadLocal (r : Arm64.Reg) (off : BitVec 12) := Arm64.Instr.addSubImm .W64 .ADD r .sp off false
private def moveReg (dst src : Arm64.Reg) := Arm64.Instr.logicalShift .W64 .ORR dst .xzr src .LSL 0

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
    .stp .W64 .x9 .x10 (.Offset .x19 0), .stp .W64 .x11 .x12 (.Offset .x19 16#64), .moveWide .W64 .MOVZ .x0 0 0]

theorem power_decodes :
    checkStraightLine powerProgram 0 powerSave = true ∧
    checkStraightLine powerProgram 32 powerSetup = true ∧
    checkStraightLine powerProgram 72 powerSquareArgs = true ∧
    decodeAt powerProgram 84 = some (.bl (BitVec.ofNat 64 multiplierOffset - 84#64)) ∧
    [88, 92, 96, 100].map (decodeAt powerProgram) = powerProbe.map some ∧
    checkStraightLine powerProgram 104 powerProductArgs = true ∧
    decodeAt powerProgram 116 = some (.bl (BitVec.ofNat 64 multiplierOffset - 116#64)) ∧
    checkStraightLine powerProgram 120 powerLatch = true ∧
    checkStraightLine powerProgram 128 powerOutput = true ∧
    checkStraightLine powerProgram 148 powerRestore = true := by decide +kernel

theorem multiplier_bytes : multiplierInstructions = Ed25519PublicKeyImage.ARM64.fe_mul := rfl

end Crypto.Ed25519.FePow.ARM64
