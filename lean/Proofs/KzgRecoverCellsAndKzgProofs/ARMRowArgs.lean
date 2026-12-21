import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)


def input (s : State) := s.readReg64 .x21 + (s.readReg64 .x26 <<< 11)
def output (s : State) := s.readReg64 .x22 + (s.readReg64 .x26 <<< 11)

theorem arguments (s : State) :
    let t := runDecoded (code .args) s
    t.readReg64 .x0 = input s ∧
    t.readReg64 .x1 = s.pc + 1072#64 ∧
    t.readReg64 .x2 = output s ∧
    t.pc = s.pc + 12#64 ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    bank t = bank s ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26 := by
  simp (config := {decide := true}) [code,bank,input,output,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms arguments
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
