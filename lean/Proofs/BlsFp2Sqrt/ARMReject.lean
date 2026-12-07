import Proofs.BlsFp2Sqrt.ARMBranch
import Proofs.BlsFp2Sqrt.ARMReturn

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def rejectBranch : Instr := .cbz .W64 false .x21 68#64

def rejectStatus : Instr := .moveWide .W64 .MOVZ .x0 10 0

def rejected (s : State) : State :=
  ((s.writeReg64 .x0 10#64).setPC (s.pc + 72#64))

theorem reject_branch_code : decodeAt wrapperImage 396 = some rejectBranch := by decide +kernel
theorem reject_status_code : checkStraightLine wrapperImage 464 [rejectStatus] = true := by decide +kernel

theorem reject_effect (s : State) (norm : s.readReg64 .x21 = 0#64) :
    execute rejectStatus (execute rejectBranch s) = rejected s := by
  rw [rejectBranch, compare_branch_state, norm]
  simp (config := {decide := true}) [execute, rejectStatus, rejected, execInstWithSvc, execMoveWide,
    State.setPC, State.advancePC, State.writeReg, State.writeReg64, BitVec.add_assoc]
  all_goals rfl

theorem reject_path {base : Address} {s : State} (pc : s.pc = base + 396#64)
    (live : s.status = .Running) (norm : s.readReg64 .x21 = 0#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (rejected s) ∧
      events = [⟨s.pc, s.pc + 68#64, s.sp, s.sp, []⟩,
        ⟨s.pc + 68#64, s.pc + 72#64, s.sp, s.sp, []⟩] := by
  have branch := branch_at false Reg.x21 68#64 pc (by decide : 396 < 2^64)
    live loaded reject_branch_code
  have jumped : execute rejectBranch s = s.setPC (s.pc + 68#64) := by
    rw [rejectBranch, compare_branch_state, norm]
    rfl
  change LinkedExecution (imageAt base) s [instructionObservation rejectBranch s]
    (execute rejectBranch s) at branch
  rw [jumped] at branch
  have code : (s.setPC (s.pc + 68#64)).pc = base + BitVec.ofNat 64 464 := by
    change s.pc + 68#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have effect : runDecoded [rejectStatus] (s.setPC (s.pc + 68#64)) = rejected s := by
    rw [← jumped]
    exact reject_effect s norm
  have running : (runDecoded [rejectStatus] (s.setPC (s.pc + 68#64))).status = .Running := by
    rw [effect]
    exact live
  obtain ⟨trace, replay⟩ := fragment_replay reject_status_code code (branch.keeps_code loaded) running
  have steps : LinkedExecution (imageAt base) (s.setPC (s.pc + 68#64)) trace
      (runDecoded [rejectStatus] (s.setPC (s.pc + 68#64))) :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted reject_status_code)
  rw [effect] at steps
  refine ⟨_, branch.append steps, ?_⟩
  rw [replay.decoded_events]
  change [instructionObservation rejectBranch s,
    instructionObservation rejectStatus (s.setPC (s.pc + 68#64))] = _
  have skip : instructionObservation rejectBranch s =
      ⟨s.pc, s.pc + 68#64, s.sp, s.sp, []⟩ := by
    change (⟨s.pc, (execute rejectBranch s).pc, s.sp, (execute rejectBranch s).sp,
      dataAccesses rejectBranch s⟩ : InstructionObservation) = _
    rw [jumped]
    rfl
  rw [skip]
  have ran : execute rejectStatus (s.setPC (s.pc + 68#64)) = rejected s := by
    rw [← jumped]
    exact reject_effect s norm
  change ([_, ⟨(s.setPC (s.pc + 68#64)).pc, (execute rejectStatus (s.setPC (s.pc + 68#64))).pc,
    (s.setPC (s.pc + 68#64)).sp, (execute rejectStatus (s.setPC (s.pc + 68#64))).sp,
    dataAccesses rejectStatus (s.setPC (s.pc + 68#64))⟩] : List InstructionObservation) = _
  rw [ran]
  rfl

end Crypto.BlsFp2Sqrt.ARM64
