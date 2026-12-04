import Proofs.ModularAdd.ARMFlags
import Proofs.ARM64.ImportedTraceRelation

namespace Crypto.P256.ModAdd.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def lowRegs (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6, s.readReg64 .x7⟩

def highRegs (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x8, s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11⟩

def addCode : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x4 .x4 .x8 .LSL 0,
   .addSubCarry .W64 .ADDS .x5 .x5 .x9,
   .addSubCarry .W64 .ADDS .x6 .x6 .x10,
   .addSubCarry .W64 .ADDS .x7 .x7 .x11,
   .addSubCarry .W64 .ADD .x12 .xzr .xzr]

private theorem add_word_result (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).1 = (addWord a b carry).1 := (addWithCarry64_word a b carry).1

private theorem add_word_carry (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).2.c = (addWord a b carry).2 := (addWithCarry64_word a b carry).2

private theorem add_carry_only (carry : Bool) :
    (addWord 0#64 0#64 carry).1 = BitVec.ofNat 64 carry.toNat := by
  cases carry <;> decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem add_registers (s : Arm64.State) :
    let out := runDecoded addCode s
    let result := addLimbs (lowRegs s) (highRegs s)
    lowRegs out = result.1 ∧ out.readReg64 .x12 = BitVec.ofNat 64 result.2.toNat ∧
      out.pc = s.pc + 20#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [addCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
    lowRegs, highRegs, addLimbs, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    add_carry_only, add_word_result, add_word_carry, BitVec.add_assoc]

end Crypto.P256.ModAdd.ARM64
