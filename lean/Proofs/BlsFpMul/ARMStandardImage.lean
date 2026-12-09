import Models.BlsFpMulImage
import Models.BlsFpMulStandardImage
import Proofs.ARM64.ImportedRound
import Proofs.Keccak256.ARM64Code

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
