import Proofs.Ed25519PublicKey.ARM64PointSnapshot

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt callerEnter callerLeave)

def pointMulProgram := routineImage Ed25519PublicKeyImage.ARM64.point_mul
def mulSave := callerEnter 384#12
def mulRestore := callerLeave 384#12
def mulPointerCode : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0, .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
    .addSubImm .W64 .ADD .x15 .sp 0#12 false]
def mulBaseCode := (List.range 4).flatMap (fun i => snapshotCoordinate .x2 (32*i) (256+32*i))

def neutralCoordinate (i : Nat) : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x13 .x15 (BitVec.ofNat 12 (32*i)) false,
    .moveWide .W64 .MOVZ .x9 (if i = 1 ∨ i = 2 then 1#16 else 0#16) 0,
    .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16#64)]

def neutralCode := (List.range 4).flatMap neutralCoordinate
def mulIndexCode : List Arm64.Instr := [.moveWide .W64 .MOVZ .x21 255#16 0]
def mulDoubleArgs : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false, .addSubImm .W64 .ADD .x1 .sp 0#12 false]
def mulAddArgs : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 128#12 false, .addSubImm .W64 .ADD .x1 .sp 0#12 false,
    .addSubImm .W64 .ADD .x2 .sp 256#12 false]

def mulMaskCode : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x9 .x21 3 63,
    .ldr .W32 .B8 false .x9 (.RegOffset .x20 .x9 .UXTX 0),
    .logicalImm .W64 .AND .x10 .x21 7#64,
    .dataProc2 .W64 .LSRV .x9 .x9 .x10, .logicalImm .W64 .AND .x9 .x9 1#64,
    .addSubShift .W64 .SUB .x9 .xzr .x9 .LSL 0, .moveWide .W64 .MOVZ .x10 0#16 0]

def mulSelectWord : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x11 (.RegOffset .sp .x10 .UXTX 0),
    .addSubImm .W64 .ADD .x12 .x10 128#12 false,
    .ldr .W64 .X64 false .x12 (.RegOffset .sp .x12 .UXTX 0),
    .logicalShift .W64 .EOR .x12 .x12 .x11 .LSL 0, .logicalShift .W64 .AND .x12 .x12 .x9 .LSL 0,
    .logicalShift .W64 .EOR .x11 .x11 .x12 .LSL 0,
    .str .X64 .x11 (.RegOffset .sp .x10 .UXTX 0),
    .addSubImm .W64 .ADD .x10 .x10 8#12 false, .addSubImm .W64 .SUBS .xzr .x10 128#12 false,
    .bCond .CC (-36#64)]

def mulLatch : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x21 .x21 1#12 false, .bCond .GE (-100#64)]

def mulOutputCoordinate (i : Nat) : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x13 .x15 (BitVec.ofNat 12 (32*i)) false,
    .addSubImm .W64 .ADD .x14 .x19 (BitVec.ofNat 12 (32*i)) false,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16#64),
    .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16#64)]

def mulOutputCode := [.addSubImm .W64 .ADD .x15 .sp 0#12 false] ++ (List.range 4).flatMap mulOutputCoordinate

theorem pointMul_decodes :
    checkStraightLine pointMulProgram 0 mulSave = true ∧
    checkStraightLine pointMulProgram 32 mulPointerCode = true ∧
    checkStraightLine pointMulProgram 44 mulBaseCode = true ∧
    checkStraightLine pointMulProgram 140 neutralCode = true ∧
    checkStraightLine pointMulProgram 204 mulIndexCode = true ∧
    checkStraightLine pointMulProgram 208 mulDoubleArgs = true ∧
    decodeAt pointMulProgram 216 = some (.bl (1008#64 - 216#64)) ∧
    checkStraightLine pointMulProgram 220 mulAddArgs = true ∧
    decodeAt pointMulProgram 232 = some (.bl (448#64 - 232#64)) ∧
    (List.range 7).map (fun n => decodeAt pointMulProgram (236+4*n)) = mulMaskCode.map some ∧
    checkStraightLine pointMulProgram 264 mulSelectWord = true ∧
    checkStraightLine pointMulProgram 304 mulLatch = true ∧
    checkStraightLine pointMulProgram 312 mulOutputCode = true ∧
    checkStraightLine pointMulProgram 412 mulRestore = true := by decide +kernel

end Crypto.Ed25519.PublicKey.ARM64
