import Proofs.BlsFp12CyclotomicPow.ARMControl
import Proofs.BlsFp12CyclotomicPow.ARMZero

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move pairSource pairTarget)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append addImm)

def saveArgs : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 576 false, move .x19 .x2, move .x20 .x0, .ldr .W64 .X64 false .x21 (.Offset .x1 0#64)]

theorem capture_split : capture = saveCode 96#64 ++ saveArgs := rfl

set_option maxRecDepth 10000 in
theorem saved_args (s : Arm64.State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    let out := runDecoded saveArgs s
    out.readReg64 .x19 = s.readReg64 .x2 ∧ out.readReg64 .x20 = s.readReg64 .x0 ∧
    out.readReg64 .x21 = s.mem.read64 (s.readReg64 .x1) ∧
    out.mem = s.mem ∧ out.pc = s.pc + 16#64 ∧ out.sp = s.sp - 576#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at r
  simp (config := {decide := true}) [saveArgs, Arm64.execAddSubImm, Arm64.evalAddSub, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.execLdr, Arm64.evalLogical, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.Memory.readSized,
    Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc, r]
  exact Crypto.ARM64.Imported.addWithCarry64_sub _ 576#64

def copyArgs : List Arm64.Instr := [addImm .x11 .x20 0, addImm .x12 .x19 0]

theorem copy_args (s : Arm64.State) :
    let out := runDecoded copyArgs s
    pairSource out = s.readReg64 .x20 ∧ pairTarget out = s.readReg64 .x19 ∧
    out.mem = s.mem ∧ out.pc = s.pc + 8#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [copyArgs, pairSource, pairTarget, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, BitVec.add_assoc]

theorem one_args (s : Arm64.State) :
    let out := runDecoded zeroSource s
    pairSource out = s.pc + 24720#64 ∧ pairTarget out = s.readReg64 .x19 ∧
    out.mem = s.mem ∧ out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [zeroSource, pairSource, pairTarget, addImm, runDecoded,
    arm64OneDelta, arm64OneOffset, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.advancePC, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.ARM64
