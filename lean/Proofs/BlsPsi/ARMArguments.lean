import Proofs.BlsPsi.ARMHead

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)

structure PureArguments (s t : State) (advance : Address) : Prop where
  pc : t.pc = s.pc+advance
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  active : t.status = s.status
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  mask : t.readReg64 .x22 = s.readReg64 .x22

theorem add_arg (s : State) (d r : Reg) (n : BitVec 12) :
    execute (addImm d r n) s = (s.writeReg64 d (s.readReg64 r+n.zeroExtend 64)).advancePC := by
  simp [addImm,execute,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,addWithCarry64_add]

def affineReady (s : State) := runDecoded affineArgs s

theorem affine_arguments (s : State) :
    PureArguments s (affineReady s) 8#64 ∧
      (affineReady s).readReg64 .x0 = s.readReg64 .x20 ∧ (affineReady s).readReg64 .x1 = s.sp := by
  have step : affineReady s = execute (addImm .x1 .sp 0) (execute (addImm .x0 .x20 0) s) := rfl
  rw [step,add_arg,add_arg]
  constructor
  · constructor <;> simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc] <;> rfl
  · simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc]

def negReady (y : Bool) (s : State) := runDecoded (negArgs y) s

theorem neg_arguments (s : State) (y : Bool) :
    PureArguments s (negReady y s) 8#64 ∧
      (negReady y s).readReg64 .x0 = s.sp+240#64 ∧
        (negReady y s).readReg64 .x1 = s.sp+(if y then 144#64 else 48#64) := by
  have step : negReady y s =
      execute (addImm .x1 .sp (if y then 144 else 48)) (execute (addImm .x0 .sp 240) s) := rfl
  rw [step,add_arg,add_arg]
  constructor
  · constructor <;> simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc] <;> rfl
  · cases y <;> simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc] <;> rfl

def mulReady (y : Bool) (s : State) := runDecoded (mulArgs y) s

theorem mul_arguments (s : State) (y : Bool) :
    PureArguments s (mulReady y s) 12#64 ∧
      (mulReady y s).readReg64 .x0 = s.sp+(if y then 96#64 else 0#64) ∧
      (mulReady y s).readReg64 .x1 = s.readReg64 .x21+(if y then 96#64 else 0#64) ∧
      (mulReady y s).readReg64 .x2 = s.sp+192#64 := by
  have step : mulReady y s = execute (addImm .x2 .sp 192)
      (execute (addImm .x1 .x21 (if y then 96 else 0)) (execute (addImm .x0 .sp (if y then 96 else 0)) s)) := rfl
  rw [step,add_arg,add_arg,add_arg]
  constructor
  · constructor <;> simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc] <;> rfl
  · cases y <;> simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc] <;> rfl

end Crypto.BlsPsi.ARM64
