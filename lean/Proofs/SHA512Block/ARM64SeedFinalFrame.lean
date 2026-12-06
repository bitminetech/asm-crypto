import Std.Tactic.BVDecide
import Proofs.SHA512Block.ARM64SeedDigestReference
import Proofs.SHA512Block.ARM64SeedUpdate

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def finalArgs : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
    .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
    .addSubImm .W64 .ADD .x21 .x19 72#12 false]

def finalSaved (s : Arm64.State) := runDecoded (SeedRoutine.finalize.save) s
def finalStarted (s : Arm64.State) := runDecoded finalArgs (finalSaved s)

private theorem finalArgs_checked : checkStraightLine seedFinalProgram 28 finalArgs = true := by decide +kernel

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

private theorem finalSaved_pc (s : Arm64.State) (frame : SeedFrameGrants s) :
    (finalSaved s).pc = s.pc + 28#64 := by
  unfold finalSaved SeedRoutine.save
  rw [Crypto.HMACSHA256.ARM64.enter_code s _ frame.aligned frame.bottom frame.write]
  rfl

theorem finalStart_replays (base : Word) (s : Arm64.State) (frame : SeedFrameGrants s)
    (entry : s.pc = base) (code : (seedFinalProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    FinalPath base s (finalStarted s) ∧ (finalStarted s).pc = base + 40#64 ∧
      (finalStarted s).status = .Running := by
  have saved := seedFrame_enter .finalize s frame
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using entry
  have first : FinalPath base s (finalSaved s) :=
    FinalPath.fragment (seedFrames_decodes .finalize).1 entryPC code (saved.status.trans live)
  have args := finalArgs_effect (finalSaved s)
  have savedPC : (finalSaved s).pc = base + 28#64 := (finalSaved_pc s frame).trans (congrArg (· + 28#64) entry)
  have ready := args.status.trans (saved.status.trans live)
  have second := FinalPath.fragment finalArgs_checked savedPC (first.keepCode code) ready
  refine ⟨first.trans second, ?_, ready⟩
  rw [show (finalStarted s).pc = _ from args.pc, savedPC, BitVec.add_assoc]
  rfl

def finalReturning (s : Arm64.State) := runDecoded seedStatusZero s
def finalReturned (s : Arm64.State) := runDecoded SeedRoutine.finalize.restore (finalReturning s)

private theorem finalStatus_checked : checkStraightLine seedFinalProgram 196 seedStatusZero = true := by decide +kernel

theorem finalReturn_replays (base : Word) (s ready : Arm64.State)
    (frame : SeedFrameReturn .finalize s (finalReturning ready))
    (pc : ready.pc = base + 196#64) (code : (seedFinalProgram base).CodeLoaded ready.mem)
    (live : s.status = .Running) :
    FinalPath base ready (finalReturned ready) ∧
      SeedFrameRestored s (finalReturning ready) (finalReturned ready) := by
  have status : (finalReturning ready).status = .Running := frame.status.trans live
  have zeroPC : (finalReturning ready).pc = base + 200#64 := by
    change ready.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have step := FinalPath.fragment finalStatus_checked pc code status
  have restored := seedFrame_leave .finalize s (finalReturning ready) frame
  have tail := FinalPath.fragment (seedFrames_decodes .finalize).2 zeroPC (step.keepCode code)
    (restored.status.trans live)
  exact ⟨step.trans tail, restored⟩

end Crypto.SHA512Block.ARM64
