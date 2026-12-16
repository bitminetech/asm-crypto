import Proofs.KzgCosetFft.ARMFirst
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events frameEnterEvents
  enter_code enteredState)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.ChaCha20.ARM64 (execute)

def straightObs (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩


set_option maxHeartbeats 800000
set_option maxRecDepth 13000

def dispatchTrace (base sp flag : Word) (inv : Bool) :=
  frameEnterEvents base sp 96 ++
    [straightObs (base + 28#64) (sp - 96#64),straightObs (base + 32#64) (sp - 96#64),
     straightObs (base + 36#64) (sp - 96#64),straightObs (base + 40#64) (sp - 96#64),
     ⟨base + 44#64,base + 48#64,sp - 96#64,sp - 96#64,[⟨false,flag,8⟩]⟩,
     ⟨base + 48#64,base + (if inv then 84#64 else 52#64),sp - 96#64,sp - 96#64,[]⟩]

open Crypto.HMACSHA256.ARM64 (frameMem saveCode)
theorem dispatch_trace {base : Word} {s : State} (pc : s.pc = base) (save : SaveGrants s) (inv : Bool)
    (read : (frameMem s 96).canRead (s.readReg64 .x3) 8 = true)
    (flag : (frameMem s 96).read64 (s.readReg64 .x3) = if inv then 1#64 else 0#64) :
    decodedEvents (enterCode ++ [branch]) s = dispatchTrace base s.sp (s.readReg64 .x3) inv := by
  let moves := [mov .x19 .x0,mov .x20 .x1,mov .x21 .x2,mov .x22 .x3]
  have code : enterCode = (saveCode 96 ++ moves) ++ [readFlag] := rfl
  have saveTrace := save_code_events s 96 save.aligned save.saveAligned save.writes
  have st := enter_code s 96 save.aligned save.saveAligned save.writes
  have moveTrace (t : State) : decodedEvents moves t =
      [straightObs t.pc t.sp,straightObs (t.pc + 4#64) t.sp,straightObs (t.pc + 8#64) t.sp,
        straightObs (t.pc + 12#64) t.sp] := by
    change [straightObs t.pc t.sp,straightObs (t.pc + 4#64) t.sp,straightObs (t.pc + 4#64 + 4#64) t.sp,
        straightObs (t.pc + 4#64 + 4#64 + 4#64) t.sp] = _
    simp only [BitVec.add_assoc]
    rfl
  have arg : (saved s).readReg64 .x3 = s.readReg64 .x3 := by
    simp (config := {decide := true}) [saved,enteredState,State.writeReg64,State.readReg64,State.setMem,State.setPC,
      RegFile.read,RegFile.write,Reg.x20,Reg.x29,Reg.x19,Reg.x21,Reg.x22,Reg.x3]
  have mem : (saved s).mem = frameMem s 96 := rfl
  have readTrace : decodedEvents [readFlag] (saved s) =
      [⟨base + 44#64,base + 48#64,s.sp - 96#64,s.sp - 96#64,[⟨false,s.readReg64 .x3,8⟩]⟩] := by
    change [InstructionObservation.mk (s.pc + 44#64) (execute readFlag (saved s)).pc (s.sp - 96#64)
      (execute readFlag (saved s)).sp [⟨false,(saved s).readReg64 .x3 + 0#64,8⟩]] = _
    rw [read_effect _ (by rw [arg,mem];exact read),arg,BitVec.add_zero]
    change [InstructionObservation.mk (s.pc + 44#64) (s.pc + 44#64 + 4#64) _ (s.sp - 96#64) _] = _
    rw [pc,BitVec.add_assoc]
    rfl
  let t := ((saved s).writeReg64 .x9 (if inv then 1#64 else 0#64)).advancePC
  have branchTrace : decodedEvents [branch] t =
      [⟨base + 48#64,base + (if inv then 84#64 else 52#64),s.sp - 96#64,s.sp - 96#64,[]⟩] := by
    change [InstructionObservation.mk (s.pc + 44#64 + 4#64) (execute branch t).pc (s.sp - 96#64)
      (execute branch t).sp []] = _
    unfold t
    rw [dispatch_effect]
    change [InstructionObservation.mk _ (s.pc + _) _ (s.sp - 96#64) []] = _
    rw [pc,BitVec.add_assoc]
    rfl
  rw [decodedEvents_append,enter_effect s save inv read flag,branchTrace,code,decodedEvents_append,
    setup s save,readTrace,decodedEvents_append,saveTrace,st,moveTrace]
  simp [dispatchTrace,enteredState,pc,BitVec.add_assoc]


def forwardTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 52#64) sp, ⟨base + 56#64,shiftBase base,sp,sp,[]⟩]

theorem forward_trace {base : Word} {s : State} (pc : s.pc = base + 52#64) :
    decodedEvents forwardCode s = forwardTrace base s.sp := by
  have trace : decodedEvents firstShift s = [straightObs (s.pc) s.sp] := rfl
  rw [forwardCode,decodedEvents_append,firstShift_effect base s pc,trace]
  change _ ++ [InstructionObservation.mk (base + 56#64) (base + 56#64 + _) s.sp s.sp []] = _
  simp only [pc,BitVec.add_assoc]
  rfl

def transformTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 60#64) sp, straightObs (base + 64#64) sp, straightObs (base + 68#64) sp, straightObs (base + 72#64) sp, ⟨base + 76#64,fftBase base,sp,sp,[]⟩]

theorem transform_trace {base : Word} {s : State} (pc : s.pc = base + 60#64) :
    decodedEvents transformCode s = transformTrace base s.sp := by
  have trace : decodedEvents secondFft s = [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64 + 4#64) s.sp] := rfl
  rw [transformCode,decodedEvents_append,secondFft_effect base s pc,trace]
  change _ ++ [InstructionObservation.mk (base + 76#64) (base + 76#64 + _) s.sp s.sp []] = _
  simp only [pc,BitVec.add_assoc]
  rfl

def inverseTrace (base sp : Word) : List InstructionObservation :=
  [⟨base + 84#64,fftBase base,sp,sp,[]⟩]

theorem inverse_trace {base : Word} {s : State} (pc : s.pc = base + 84#64) :
    decodedEvents inverseCode s = inverseTrace base s.sp := by
  change [InstructionObservation.mk s.pc (s.pc + _) s.sp s.sp []] = _
  rw [pc,BitVec.add_assoc]
  rfl

def scaleTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 88#64) sp, straightObs (base + 92#64) sp, straightObs (base + 96#64) sp, ⟨base + 100#64,shiftBase base,sp,sp,[]⟩]

theorem scale_trace {base : Word} {s : State} (pc : s.pc = base + 88#64) :
    decodedEvents scaleCode s = scaleTrace base s.sp := by
  have trace : decodedEvents secondShift s = [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64) s.sp] := rfl
  rw [scaleCode,decodedEvents_append,secondShift_effect base s pc,trace]
  change _ ++ [InstructionObservation.mk (base + 100#64) (base + 100#64 + _) s.sp s.sp []] = _
  simp only [pc,BitVec.add_assoc]
  rfl

def skipTrace (base sp : Word) : List InstructionObservation :=
  [⟨base + 80#64,base + 104#64,sp,sp,[]⟩]

theorem skip_trace {base : Word} {s : State} (pc : s.pc = base + 80#64) :
    decodedEvents [skip] s = skipTrace base s.sp := by
  change [InstructionObservation.mk s.pc (s.pc + _) s.sp s.sp []] = _
  rw [pc,BitVec.add_assoc]
  rfl

end Crypto.Kzg.CosetFft.ARM64
