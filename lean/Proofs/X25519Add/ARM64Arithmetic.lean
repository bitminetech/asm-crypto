import Models.X25519AddImage
import Proofs.X25519Add.Limbs
import Proofs.Poly1305.ARM64Emit
import Proofs.Poly1305.ARM64BlockMultiply

namespace Crypto.X25519.Add.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def loads : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x1 0),
   .ldp .W64 false .x5 .x6 (.Offset .x1 16),
   .ldp .W64 false .x7 .x8 (.Offset .x2 0),
   .ldp .W64 false .x9 .x10 (.Offset .x2 16)]

def sum : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x3 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .x8,
   .addSubCarry .W64 .ADDS .x5 .x5 .x9,
   .addSubCarry .W64 .ADDS .x6 .x6 .x10]

def readCarry : Arm64.Instr := .condSelect .W64 .CSINC .x11 .xzr .xzr .CC
def scaleCarry : Arm64.Instr := .dataProc3 .W64 .MADD .x11 .x11 .x12 .xzr

def fold : List Arm64.Instr :=
  [readCarry, .moveWide .W64 .MOVZ .x12 38#16 0, scaleCarry,
   .addSubShift .W64 .ADDS .x3 .x3 .x11 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .xzr,
   .addSubCarry .W64 .ADDS .x5 .x5 .xzr,
   .addSubCarry .W64 .ADDS .x6 .x6 .xzr]

def finalFold : List Arm64.Instr :=
  [readCarry, scaleCarry, .addSubShift .W64 .ADD .x3 .x3 .x11 .LSL 0]

def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x0 0), .stp .W64 .x5 .x6 (.Offset .x0 16)]

def program : List Arm64.Instr := loads ++ sum ++ fold ++ finalFold ++ stores ++ [.ret .lr]

set_option maxRecDepth 8192 in
theorem exact_program :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

def leftWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6⟩

def rightWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x7, s.readReg64 .x8, s.readReg64 .x9, s.readReg64 .x10⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem sum_effect (s : Arm64.State) :
    let out := runDecoded sum s
    (leftWords out, out.pstate.c) = addLimbs (leftWords s) (rightWords s) := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [sum, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, leftWords, rightWords,
    addLimbs, result, carry, Arm64.shiftVal, Arm64.shift64]

private theorem scale_mask (c : Bool) :
    (if c = false then 0#64 else 38#64) = mask38 c := by cases c <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem fold_effect (s : Arm64.State) :
    let out := runDecoded fold s
    (leftWords out, out.pstate.c) = addCarry38 (leftWords s, s.pstate.c) ∧
      out.readReg64 .x12 = 38#64 := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [fold, readCarry, scaleCarry, runDecoded, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execMoveWide, Arm64.execDataProc3,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x11, Arm64.Reg.x12, leftWords, addCarry38, addLimbs, result, carry, Arm64.shiftVal, Arm64.shift64, scale_mask]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem final_fold_effect (s : Arm64.State) (constant : s.readReg64 .x12 = 38#64) :
    leftWords (runDecoded finalFold s) = addLastCarry38 (leftWords s, s.pstate.c) := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  simp (config := {decide := true}) [finalFold, readCarry, scaleCarry, runDecoded, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execDataProc3, Arm64.execAddSubShift,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x11, Arm64.Reg.x12, leftWords, addLastCarry38,
    result, Arm64.shiftVal, Arm64.shift64, scale_mask, Crypto.Poly1305.addWord_add, constant]

end Crypto.X25519.Add.ARM64
