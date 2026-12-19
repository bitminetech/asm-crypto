import Proofs.BlsMillerLoop.ARMPorts
import Proofs.BlsMillerLoop.ARMCode

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)

structure Pointers (b : Buffers) (s : Arm64.State) : Prop where
  acc : s.readReg64 .x19 = b.f
  work : s.readReg64 .x22 = b.work

structure Prepared (s t : Arm64.State) (len : Word) : Prop where
  pc : t.pc = s.pc + len
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  reg0 : t.readReg64 .x19 = s.readReg64 .x19
  reg1 : t.readReg64 .x22 = s.readReg64 .x22
  reg2 : t.readReg64 .x25 = s.readReg64 .x25
  reg3 : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  reg4 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  reg5 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  reg6 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  reg7 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  reg8 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  reg9 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  reg10 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  reg11 : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  reg12 : t.vregs = s.vregs
  reg13 : t.fpsr = s.fpsr
  reg14 : t.tpidrEl0 = s.tpidrEl0

variable {s : Arm64.State} {b : Buffers} {i : Nat}

theorem prepare_double (h : Pointers b s) (row : s.readReg64 .x25 = b.row i) :
    let t := runDecoded (stepArgs false) s
    Prepared s t 12#64 ∧ DoubleArgs b i t := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [stepArgs,move,runDecoded,addImm,
      Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
      Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,← row,← work,BitVec.add_assoc]

theorem prepare_add (h : Pointers b s) (row : s.readReg64 .x25 = b.row i) :
    let t := runDecoded (stepArgs true) s
    Prepared s t 16#64 ∧ AddArgs b i t := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [stepArgs,move,runDecoded,addImm,
      Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
      Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,← row,← work,BitVec.add_assoc]

theorem prepare_square (h : Pointers b s) :
    let t := runDecoded (squareArgs) s
    Prepared s t 8#64 ∧ (t.readReg64 .x0 = b.f ∧ t.readReg64 .x1 = b.work) := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [squareArgs,runDecoded,addImm,
      Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
      Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,← acc,← work,BitVec.add_assoc]

theorem prepare_multiply (h : Pointers b s) :
    let t := runDecoded (mulArgs) s
    Prepared s t 12#64 ∧ (t.readReg64 .x0 = b.f ∧ t.readReg64 .x1 = b.work ∧ t.readReg64 .x2 = b.temp) := by
  obtain ⟨acc,work⟩ := h
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [mulArgs,squareArgs,runDecoded,addImm,
      Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
      Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,Buffers.temp,← acc,← work,BitVec.add_assoc]

#print axioms prepare_double
#print axioms prepare_add
#print axioms prepare_square
#print axioms prepare_multiply

end Crypto.BlsMillerLoop.ARM64
