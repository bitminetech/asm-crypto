import Proofs.BlsKeyCacheFill.ARMTransfer

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyCacheFill.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

theorem validateArgs_bytes : validateArgs =
    [Crypto.X25519.Mul.ARM64.mov .x0 .x23, addImm .x1 .sp 0] := by decide +kernel

theorem validateArgs_effect (s : State) :
    let t := runDecoded validateArgs s
    t.readReg64 .x0 = s.readReg64 .x23 ∧
    t.readReg64 .x1 = s.sp ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [validateArgs_bytes, Crypto.X25519.Mul.ARM64.mov, execLogicalShift, evalLogical,shiftVal,shift64, execMoveWide,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

def pointHead := [addImm .x11 .sp 0,addImm .x12 .x24 56]
def keyHead := [addImm .x11 .x23 0,addImm .x12 .x24 8]
def storeStatus : List Instr := [.str .W64 .x9 (.Offset .x24 0)]
def setValid : List Instr := [.moveWide .W64 .MOVZ .x9 1 0]

theorem store_bytes :
    branch = [.moveWide .W64 .MOVZ .x9 2 0,.cbz .W64 true .x0 64#64] ∧
    copyPoint = pointHead ++ (List.replicate 6 copyPair).flatten ++ setValid ∧
    storeEntry = storeStatus ++ keyHead ++ (List.replicate 3 copyPair).flatten ∧
    iterate = [addImm .x20 .x20 1,.b (-252#64)] := by decide +kernel

end Crypto.BlsKeyCacheFill.ARM64
