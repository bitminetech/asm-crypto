import Proofs.KzgChallenge.ARMCapacity
import Proofs.ARM64.ImportedArithmetic

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (Instr State Reg)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def movePointer (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def argumentsCode : List Instr :=
  [movePointer .x19 .x3, movePointer .x20 .x0, movePointer .x21 .x1,
   .addSubImm .W64 .ADD .x22 .x2 8 false]

def argumentState (s : State) : State :=
  let result := s.writeReg64 .x19 (s.readReg64 .x3)
  let blob := result.writeReg64 .x20 (s.readReg64 .x0)
  let commitment := blob.writeReg64 .x21 (s.readReg64 .x1)
  let work := commitment.writeReg64 .x22 (s.readReg64 .x2 + 8#64)
  work.setPC (s.pc + 16#64)

theorem probe_arguments (profile : Profile) :
    checkStraightLine (routineImage (chunks profile.probe)) 48 argumentsCode = true := by
  cases profile <;> decide +kernel

theorem delivery_arguments (profile : Profile) :
    checkStraightLine (routineImage (chunks profile.delivery)) 48 argumentsCode = true := by
  cases profile <;> decide +kernel

theorem argument_effect (s : State) : runDecoded argumentsCode s = argumentState s := by
  simp (config := {decide := true}) [argumentsCode, movePointer, argumentState, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, BitVec.add_assoc, addWithCarry64_add]

theorem copied_registers (s : State) :
    let out := runDecoded argumentsCode s
    out.readReg64 .x19 = s.readReg64 .x3 ∧ out.readReg64 .x20 = s.readReg64 .x0 ∧
      out.readReg64 .x21 = s.readReg64 .x1 ∧ out.readReg64 .x22 = s.readReg64 .x2 + 8#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  rw [argument_effect]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms copied_registers

end Crypto.Kzg.Challenge.ARM64.Qualified
