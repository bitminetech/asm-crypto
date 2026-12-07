import Proofs.SHA512Block.ARM64SeedFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

def seedStatusZero : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0#16 0]

def finalArgs : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
    .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
    .addSubImm .W64 .ADD .x21 .x19 72#12 false]

def finalSaved (s : Arm64.State) := runDecoded (SeedRoutine.finalize.save) s
def finalStarted (s : Arm64.State) := runDecoded finalArgs (finalSaved s)

structure FinalArgumentView (s out : Arm64.State) : Prop where
  ctx : out.readReg64 .x19 = s.readReg64 .x0
  dst : out.readReg64 .x20 = s.readReg64 .x1
  buffer : out.readReg64 .x21 = s.readReg64 .x0 + 72#64
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 12#64
  status : out.status = s.status

theorem finalArgs_effect (s : Arm64.State) : FinalArgumentView s (runDecoded finalArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [finalArgs, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]

theorem finalStart_effect (s : Arm64.State) (frame : SeedFrameGrants s) :
    (finalStarted s).readReg64 .x19 = s.readReg64 .x0 ∧
    (finalStarted s).readReg64 .x20 = s.readReg64 .x1 ∧
    (finalStarted s).readReg64 .x21 = s.readReg64 .x0 + 72#64 := by
  have args := finalArgs_effect (finalSaved s)
  have saved := seedFrame_enter .finalize s frame
  exact ⟨args.ctx.trans saved.first, args.dst.trans saved.second, args.buffer.trans (congrArg (· + 72#64) saved.first)⟩

theorem finalSaved_pc (s : Arm64.State) (frame : SeedFrameGrants s) :
    (finalSaved s).pc = s.pc + 28#64 := by
  unfold finalSaved SeedRoutine.save
  rw [Crypto.HMACSHA256.ARM64.enter_code s _ frame.aligned frame.bottom frame.write]
  rfl

def finalReturning (s : Arm64.State) := runDecoded seedStatusZero s
def finalReturned (s : Arm64.State) := runDecoded SeedRoutine.finalize.restore (finalReturning s)

end Crypto.SHA512Block.ARM64
