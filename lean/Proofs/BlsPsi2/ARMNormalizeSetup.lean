import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMZeroStore

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def oneReady (s : State) : State := runDecoded oneStart s
def zeroReady (s : State) : State := execute zeroStart s

structure OneSetup (base : Address) (s t : State) : Prop where
  pc : t.pc = base+288#64
  constant : t.readReg64 .x11 = (oneArea base).base
  output : t.readReg64 .x12 = s.readReg64 .x19+192#64
  stack : t.sp = s.sp
  mask : t.readReg64 .x20 = s.readReg64 .x20
  point : t.readReg64 .x19 = s.readReg64 .x19
  live : t.status = s.status
  mem : t.mem = s.mem
  platform : PlatformFrame s t

theorem one_setup {base : Address} (s : State) (pc : s.pc = base+276#64) :
    OneSetup base s (oneReady s) := by
  have platform : PlatformFrame s (oneReady s) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 oneStart s (by decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,platform⟩
  all_goals
    simp (config := {decide := true}) [oneReady,oneStart,oneArea,childBase,runDecoded,
      execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,Reg.x11,Reg.x12,
      Reg.x19,Reg.x20,BitVec.add_assoc,addWithCarry64_add,pc]
  all_goals rfl

structure ZeroSetup (base : Address) (s t : State) : Prop where
  platform : PlatformFrame s t
  pc : t.pc = base+340#64
  output : t.readReg64 .x12 = s.readReg64 .x19+240#64
  stack : t.sp = s.sp
  live : t.status = s.status
  mem : t.mem = s.mem

theorem zero_setup {base : Address} (s : State) (pc : s.pc = base+336#64) :
    ZeroSetup base s (zeroReady s) := by
  refine ⟨Crypto.AES128CTR.ARM64.instruction_register_frame keepX18 s zeroStart (by decide +kernel),?_,?_,?_,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [zeroReady,zeroStart,execute,execInstWithSvc,execAddSubImm,
      evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
      RegFile.read,RegFile.write,Reg.x12,Reg.x19,BitVec.add_assoc,addWithCarry64_add,pc]
  all_goals rfl

def oneSetupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,⟨pc+8#64,pc+12#64,sp,sp,[]⟩]

theorem one_setup_events (s : State) : decodedEvents oneStart s = oneSetupEvents s.pc s.sp := by
  simp [oneStart,oneSetupEvents,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem one_setup_decoded :
    checkStraightLine (routineImage arm64Instructions) 276 oneStart = true := by decide +kernel

theorem zero_setup_decoded :
    checkStraightLine (routineImage arm64Instructions) 336 [zeroStart] = true := by decide +kernel

set_option maxRecDepth 18000 in
theorem one_setup_linked {base : Address} {s : State} (pc : s.pc = base+276#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (active : s.status = .Running) :
    LinkedExecution (imageAt base) s (oneSetupEvents s.pc s.sp) (oneReady s) := by
  obtain ⟨events,path⟩ := fragment_replay one_setup_decoded pc loaded ((one_setup s pc).live.trans active)
  rw [← one_setup_events,← path.decoded_events]
  exact @replay_linked Image (imageAt base) Image.wrapper s (oneReady s) oneStart events path
    (checkStraightLine_permitted one_setup_decoded)

set_option maxRecDepth 18000 in
theorem zero_setup_linked {base : Address} {s : State} (pc : s.pc = base+336#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (active : s.status = .Running) :
    LinkedExecution (imageAt base) s [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] (zeroReady s) := by
  obtain ⟨events,path⟩ := fragment_replay zero_setup_decoded pc loaded ((zero_setup s pc).live.trans active)
  have observed : events = [instructionObservation zeroStart s] := path.decoded_events
  have step := zero_setup s pc
  have empty : instructionObservation zeroStart s = ⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩ := by
    change (⟨s.pc,(zeroReady s).pc,s.sp,(zeroReady s).sp,[]⟩ : InstructionObservation) = _
    rw [step.pc,step.stack,pc,BitVec.add_assoc]
    rfl
  rw [← empty,← observed]
  exact @replay_linked Image (imageAt base) Image.wrapper s (zeroReady s) [zeroStart] events path
    (checkStraightLine_permitted zero_setup_decoded)

end Crypto.BlsPsi2.ARM64
