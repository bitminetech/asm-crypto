import Proofs.BlsFpNeg.ARM64StandardSerial
import Models.BlsFpNegStandardImage

namespace Crypto.BlsFpNeg.ARM64.Standard

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Keccak256.ARM64 (decodeChunk)

private def move (dst src : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .ORR dst .xzr src .LSL 0

def entryMoves : List Arm64.Instr :=
  [move .x17 .x0, move .x0 .x1, move .x1 .x17]

theorem prefix_image :
    (Crypto.BlsFpNeg.StandardImage.arm64Instructions.take 3).mapM decodeChunk = some entryMoves := by
  decide +kernel

theorem prefix_effect (s : Arm64.State) :
    let out := runDecoded entryMoves s
    out.readReg64 .x0 = s.readReg64 .x1 ∧ out.readReg64 .x1 = s.readReg64 .x0 ∧ out.readReg64 .lr = s.readReg64 .lr ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [entryMoves, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x17, Arm64.Reg.lr, BitVec.add_assoc]

#print axioms prefix_effect
end Crypto.BlsFpNeg.ARM64.Standard
