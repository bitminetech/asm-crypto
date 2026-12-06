import Proofs.SHA512Block.ARM64SeedZeroLoop
import Proofs.SHA512Block.ARM64SeedDigestLoop
import Proofs.SHA512Block.ARM64OneBlockReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)

def seedSkipCode : List Arm64.Instr :=
  [.logicalImm .W64 .AND .x10 .x9 127#64,
    .addSubImm .W64 .SUBS .xzr .x10 112#12 false, .bCond .CC 40#64]

def seedCallCode : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
    .logicalShift .W64 .ORR .x1 .xzr .x21 .LSL 0,
    .moveWide .W64 .MOVZ .x2 1#16 0, .bl 76#64]

def seedFinalProgram := routineImage Crypto.SHA512SeedImage.ARM64.final

theorem seedCompressionCall_decodes :
    checkStraightLine seedFinalProgram 80 seedSkipCode = true ∧
      [152, 156, 160, 164].mapM (decodeAt seedFinalProgram) = some seedCallCode := by decide +kernel

structure SeedSkipView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 48#64
  status : out.status = s.status

set_option maxHeartbeats 2500000 in
theorem seedSkip_effect (s : Arm64.State) (seedCount : s.readReg64 .x9 = 32#64) :
    SeedSkipView s (runDecoded seedSkipCode s) := by
  have count : s.regs.regs 9#5 = 32#64 := seedCount
  have mask : Arm64.evalLogical .W64 .AND 32#64 127#64 Arm64.PState.zero = (32#64, none) := rfl
  have branch : Arm64.ConditionHolds .CC
      (Arm64.AddWithCarry64 32#64 18446744073709551503#64 true).2 = true := by decide +kernel
  constructor <;>
    simp (config := {decide := true}) [seedSkipCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      count, mask, branch, BitVec.add_assoc]

structure SeedCallView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  context : out.readReg64 .x0 = s.readReg64 .x19
  buffer : out.readReg64 .x1 = s.readReg64 .x21
  blocks : out.readReg64 .x2 = 1#64
  stack : out.sp = s.sp
  link : out.readReg64 .lr = s.pc + 16#64
  pc : out.pc = s.pc + 88#64
  status : out.status = s.status

set_option maxHeartbeats 2500000 in
theorem seedCall_effect (s : Arm64.State) : SeedCallView s (runDecoded seedCallCode s) := by
  constructor <;>
    simp (config := {decide := true}) [seedCallCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execMoveWide, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc]

end Crypto.SHA512Block.ARM64
