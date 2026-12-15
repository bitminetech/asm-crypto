import Proofs.BlsAggregateKeys.ARMEmpty
import Proofs.BlsAggregateKeys.ARMStart
import Proofs.BlsG1Uncompress.ARMOutput

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Uncompress.ARM64 (slice copy_point pointCopyEvents point_observations)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def success : Instr := .moveWide .W64 .MOVZ .x0 0 0

theorem commit_bytes : commit = slice 0x1c0 0x210 ++ [success] := by decide +kernel

theorem success_effect (s : State) :
    let t := runDecoded [success] s
    t.readReg64 .x0 = 0#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.status = s.status ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [success,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write]

theorem commit_effect (s : State) (ready : CopyReady s s.sp (s.readReg64 .x20) 9) :
    let t := runDecoded commit s
    t.readReg64 .x0 = 0#64 ∧ t.mem = copyWords s.mem (s.readReg64 .x20) s.sp 18 ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + 84#64 := by
  have h := copy_point s ready
  rw [commit_bytes,run_append]
  obtain ⟨status,mem,sp,live,pc⟩ := success_effect (runDecoded (slice 0x1c0 0x210) s)
  refine ⟨status,mem.trans h.memory,sp.trans h.stack,live.trans h.live,?_⟩
  rw [pc,h.pc,BitVec.add_assoc];rfl

def commitTrace (pc sp out : BitVec 64) : List InstructionObservation :=
  pointCopyEvents pc sp out ++ [⟨pc+80#64,pc+84#64,sp,sp,[]⟩]

theorem commit_events (s : State) (ready : CopyReady s s.sp (s.readReg64 .x20) 9) :
    decodedEvents commit s = commitTrace s.pc s.sp (s.readReg64 .x20) := by
  have event (t : State) : decodedEvents [success] t = [⟨t.pc,t.pc+4#64,t.sp,t.sp,[]⟩] := by
    simp (config := {decide := true}) [success,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC]
  have h := copy_point s ready
  rw [commit_bytes,decodedEvents_append,point_observations s ready,event,h.pc,h.stack,BitVec.add_assoc]
  rfl

end Crypto.BlsAggregateKeys.ARM64
