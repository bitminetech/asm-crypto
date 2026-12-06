import Proofs.SHA512Block.ARM64SeedWrapperImages
import Proofs.SHA512.ARM64Effect

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64
  (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

def seedInitProgram := routineImage Crypto.SHA512SeedImage.ARM64.init

private theorem init_checked :
    checkStraightLine seedInitProgram 0 Crypto.SHA512.ARM64Ops = true := by decide +kernel

theorem seedInit_replays (base : Word) (s : Arm64.State) (ready : Crypto.SHA512.ARM64.Operands s)
    (pc : s.pc = base) (code : (seedInitProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ es, Replay (seedInitProgram base) s Crypto.SHA512.ARM64Ops es (Crypto.SHA512.ARM64.armRun s) := by
  have finished := (Crypto.SHA512.ARM64.arm_effect s ready).2.2.2.2.trans live
  exact fragment_replay init_checked (by simpa using pc) code finished

def WrapperPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (seedWrapperProgram base) s code events out ∧ code.all localInstruction = true

theorem WrapperPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine seedWrapperProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (seedWrapperProgram base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : WrapperPath base s (runDecoded code s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, replay, checkStraightLine_permitted checked⟩

theorem WrapperPath.trans {base : Word} {s mid out : Arm64.State}
    (left : WrapperPath base s mid) (right : WrapperPath base mid out) :
    WrapperPath base s out := by
  obtain ⟨a, ae, ap, aa⟩ := left
  obtain ⟨b, be, bp, ba⟩ := right
  exact ⟨a ++ b, ae ++ be, ap.append bp, by simp [aa, ba]⟩

theorem WrapperPath.keepCode {base : Word} {s out : Arm64.State} (path : WrapperPath base s out)
    (code : (seedWrapperProgram base).CodeLoaded s.mem) : (seedWrapperProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, replay, approved⟩ := path
  exact replay.keeps_code approved code

def wrapperSaved (s : Arm64.State) := runDecoded SeedRoutine.wrapper.save s
def wrapperInitSite (s : Arm64.State) := runDecoded wrapperInitArgs (wrapperSaved s)

theorem wrapperSaved_pc (s : Arm64.State) (frame : SeedFrameGrants s) :
    (wrapperSaved s).pc = s.pc + 32#64 := by
  unfold wrapperSaved SeedRoutine.save
  rw [Crypto.Poly1305.ARM64.enter_caller s _ frame.aligned frame.bottom frame.write]
  simp [Crypto.Poly1305.ARM64.reserveLocals, Crypto.HMACSHA256.ARM64.enteredState,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

private theorem wrapperInitArgs_control (s : Arm64.State) :
    let out := runDecoded wrapperInitArgs s
    out.pc = s.pc + 12#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [wrapperInitArgs, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem wrapperStart_replays (base : Word) (s : Arm64.State) (frame : SeedFrameGrants s)
    (entry : s.pc = base) (code : (seedWrapperProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) : WrapperPath base s (wrapperInitSite s) ∧
      (wrapperInitSite s).pc = base + 44#64 ∧ (wrapperInitSite s).status = .Running := by
  have saved := seedFrame_enter .wrapper s frame
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using entry
  have first : WrapperPath base s (wrapperSaved s) :=
    WrapperPath.fragment (seedFrames_decodes .wrapper).1 entryPC code (saved.status.trans live)
  have savedPC : (wrapperSaved s).pc = base + 32#64 := (wrapperSaved_pc s frame).trans (congrArg (· + 32#64) entry)
  have args := wrapperInitArgs_control (wrapperSaved s)
  have ready := args.2.trans (saved.status.trans live)
  have second := WrapperPath.fragment wrapperArgs_decodes.1 savedPC (first.keepCode code) ready
  refine ⟨first.trans second, ?_, ready⟩
  rw [show (wrapperInitSite s).pc = _ from args.1, savedPC, BitVec.add_assoc]
  rfl

end Crypto.SHA512Block.ARM64
