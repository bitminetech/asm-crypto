import Proofs.KzgRecoverCellsAndKzgProofs.ARMBlocks

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)

theorem pointers (s : State)
    (a : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    let t := runDecoded (code .pointers) s
    t.pc = s.pc + 24#64 ∧ t.mem = s.mem ∧
    t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 + s.mem.read64 (s.readReg64 .x20 + 8#64) ∧
    t.readReg64 .x21 = s.readReg64 .x21 + s.mem.read64 (s.readReg64 .x21 + 8#64) ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x0 = t.readReg64 .x20 ∧
    t.readReg64 .x1 = s.readReg64 .x20 + 16 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b
  simp (config := {decide := true}) [code,pointer,move,runDecoded,execInstWithSvc,execLdr,execAddSubShift,
    execAddSubImm,execLogicalShift,evalLogical,evalAddSub,addWithCarry64_add,shiftVal,shift64,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,a,b,BitVec.add_assoc]

#print axioms pointers
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
