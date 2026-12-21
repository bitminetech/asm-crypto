import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterLookup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Transform (Keep)


def args (s : State) := runDecoded (code .args) s
def dest (s : State) := s.readReg64 .x28 + (s.readReg64 .x9 <<< 11)
def source (s : State) := s.readReg64 .x22 + (s.readReg64 .x26 <<< 11)

theorem args_effect (s : State) :
    let t := args s
    Keep s t ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧ t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧ t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x10 = dest s ∧ t.readReg64 .x11 = source s ∧
    t.readReg64 .x12 = 128#64 := by
  simp (config := {decide := true}) [args,code,runDecoded,Keep,dest,source,execInstWithSvc,execAddSubShift,evalAddSub,addWithCarry64_add,execMoveWide,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,BitVec.add_assoc]

theorem args_trace (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .args) s = decodedEvents (code .args) t := by
  simp (config := {decide := true}) [code,decodedEvents,pc,sp,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,evalAddSub,addWithCarry64_add,execMoveWide,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,BitVec.add_assoc]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
