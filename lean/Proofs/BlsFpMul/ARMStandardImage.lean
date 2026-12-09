import Models.BlsFpMulImage
import Models.BlsFpMulStandardImage
import Proofs.ARM64.ImportedRound
import Proofs.Keccak256.ARM64Code
import Proofs.BlsFpMul.ARMCode

namespace Crypto.BlsFpMul.ARM64

open Arm64 Crypto.ARM64.Imported

def stagedMoves : List Instr :=
  [.logicalShift .W64 .ORR .x3 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x3 .LSL 0]

theorem staged_moves_decode :
    ((Standard.arm64Instructions.drop 3).take 4).mapM Crypto.Keccak256.ARM64.decodeChunk =
      some stagedMoves := by decide +kernel

theorem staged_moves_effect (s : State) :
    runDecoded stagedMoves s =
      (((s.writeReg64 .x3 (s.readReg64 .x0)).writeReg64 .x0 (s.readReg64 .x2)).writeReg64
        .x2 (s.readReg64 .x1) |>.writeReg64 .x1 (s.readReg64 .x0)).setPC (s.pc + 16#64) := by
  simp (config := {decide := true}) [stagedMoves, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem staged_pool_decode :
    (Standard.arm64Instructions[10]?).bind Crypto.Keccak256.ARM64.decodeChunk =
      some (.adr false .x20 (BitVec.ofNat 64 (Standard.arm64ModulusOffset - 40))) := by
  decide +kernel

def stagedStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

theorem staged_status_decode :
    (Standard.arm64Instructions[Standard.arm64Instructions.length - 5]?).bind
      Crypto.Keccak256.ARM64.decodeChunk = some stagedStatus := by decide +kernel

theorem staged_status_effect (s : State) :
    runDecoded [stagedStatus] s = (s.writeReg64 .x0 0).setPC (s.pc + 4#64) := by
  simp [stagedStatus, runDecoded, execInstWithSvc, execMoveWide, State.readReg,
    State.writeReg, State.writeReg64, State.setPC, State.advancePC]

/-- The staged decoded program reuses the old body with its new table displacement. -/
def stagedCode : List Instr :=
  let original := code.drop 3
  let adjusted := original.set 3 (.adr false .x20 (BitVec.ofNat 64 (Standard.arm64ModulusOffset - 40)))
  code.take 3 ++ stagedMoves ++ adjusted.take (adjusted.length - 4) ++
    [stagedStatus] ++ adjusted.drop (adjusted.length - 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem staged_decode : Standard.arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk =
    some stagedCode := by decide +kernel

/-- The staged entry has the original frame, then four argument moves. -/
theorem staged_frame_bytes :
    Standard.arm64Instructions.take 3 = arm64Instructions.take 3 := by decide +kernel

/-- After the argument moves, the operand loads are unchanged. -/
theorem staged_load_bytes :
    (Standard.arm64Instructions.drop 7).take 3 = (arm64Instructions.drop 3).take 3 := by
  decide +kernel

/-- Apart from the PC-relative table address and status instruction, the body is unchanged. -/
theorem staged_body_bytes :
    ((Standard.arm64Instructions.drop 11).take (arm64Instructions.length - 11)) =
      ((arm64Instructions.drop 7).take (arm64Instructions.length - 11)) := by
  decide +kernel

theorem staged_return_bytes :
    Standard.arm64Instructions.drop (Standard.arm64Instructions.length - 4) =
      arm64Instructions.drop (arm64Instructions.length - 4) := by decide +kernel

end Crypto.BlsFpMul.ARM64
